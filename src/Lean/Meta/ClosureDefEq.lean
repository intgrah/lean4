/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

prelude
public import Lean.Meta.GetUnfoldableConst
public import Lean.Meta.LevelDefEq
import Lean.Data.PersistentArray
import Lean.Structure
import Lean.ToExpr
import Lean.Util.CollectLooseBVars
import Lean.Meta.Match.MatcherInfo
import Lean.AuxRecursor
import Std.Data.HashMap.Raw

public section

namespace Lean.Meta.ClosureDefEq

inductive RigidHead where
  | looseBVar (idx : Nat)
  | fvar (id : FVarId)
  | axiom (name : Name) (levels : List Level)
  | ctor (name : Name) (levels : List Level)
  | recursor (name : Name) (levels : List Level)
  | quot (name : Name) (levels : List Level)
  | inductive (name : Name) (levels : List Level)
deriving BEq, Hashable

mutual

inductive Value where
  | rigid (head : RigidHead) (spine : Spine)
  | unfold (name : Name) (levels : List Level) (spine : Spine)
  | mvar (id : MVarId) (spine : Spine)
  | lam (name : Name) (binderInfo : BinderInfo) (domain : Value) (body : Closure)
  | pi (name : Name) (binderInfo : BinderInfo) (domain : Value) (body : Closure)
  | sort (level : Level)
  | lit (literal : Literal)
  | thunk (id : Nat) (env : Env) (expr : Expr)
  | app (fn arg : Value)
  | letE (name : Name) (nondep : Bool) (type value : Value) (body : Closure)
  | proj (typeName : Name) (idx : Nat) (value : Value)

inductive Spine where
  | nil
  | app (prev : Spine) (arg : Value)
  | proj (prev : Spine) (typeName : Name) (idx : Nat)

inductive Env where
  | mk (values : PersistentArray Value)

inductive Closure where
  | mk (env : Env) (body : Expr)

end

instance : Inhabited Value := ⟨.sort .zero⟩
instance : Inhabited Spine := ⟨.nil⟩
instance : Inhabited Env := ⟨.mk .empty⟩
instance : Inhabited Closure := ⟨.mk default (.sort .zero)⟩

private def Env.empty : Env := ⟨.empty⟩

private def Env.isEmpty : Env → Bool
  | ⟨values⟩ => values.isEmpty

private def Env.push : Env → Value → Env
  | ⟨values⟩, value => .mk (values.push value)

private def Env.get? : Env → Nat → Option Value
  | ⟨values⟩, idx =>
    if idx < values.size then
      some (values.get! (values.size - 1 - idx))
    else
      none

private def Spine.length : Spine → Nat
  | .nil => 0
  | .app prev _ | .proj prev _ _ => prev.length + 1

private def Spine.toApps? (spine : Spine) : Option (Array Value) := do
  let rec go : Spine → Option (Array Value)
    | .nil => some #[]
    | .app prev arg => return (← go prev).push arg
    | .proj .. => none
  go spine

private def natView : Value → Option (Option Value)
  | .lit (.natVal 0) => some none
  | .lit (.natVal (n + 1)) => some (some (.lit (.natVal n)))
  | .rigid (.ctor name _) .nil => if name == ``Nat.zero then some none else none
  | .rigid (.ctor name _) (.app .nil pred) => if name == ``Nat.succ then some (some pred) else none
  | _ => none

structure Callbacks where
  assign : Expr → Expr → MetaM Bool
  onFailure : Option (Expr → Expr → MetaM Bool) := none

private structure ApplyKey where
  beta : Bool
  fn : Value
  arg : Value

private unsafe instance : BEq ApplyKey where
  beq a b := a.beta == b.beta && ptrEq a.fn b.fn && ptrEq a.arg b.arg

private unsafe instance : Hashable ApplyKey where
  hash k := hash (k.beta, ptrAddrUnsafe k.fn, ptrAddrUnsafe k.arg)

private structure ProjectionKey where
  typeName : Name
  idx : Nat
  reduce : Bool
  value : Value

private unsafe instance : BEq ProjectionKey where
  beq a b := a.typeName == b.typeName && a.idx == b.idx && a.reduce == b.reduce &&
    ptrEq a.value b.value

private unsafe instance : Hashable ProjectionKey where
  hash k := hash (k.typeName, k.idx, k.reduce, ptrAddrUnsafe k.value)

private structure ConversionKey where
  lhs : Value
  rhs : Value
  configKey : UInt64

private unsafe instance : BEq ConversionKey where
  beq a b := ptrEq a.lhs b.lhs && ptrEq a.rhs b.rhs && a.configKey == b.configKey

private unsafe instance : Hashable ConversionKey where
  hash k := hash (ptrAddrUnsafe k.lhs, ptrAddrUnsafe k.rhs, k.configKey)

private structure ValueKey where
  value : Value

private unsafe instance : BEq ValueKey where
  beq a b := ptrEq a.value b.value

private unsafe instance : Hashable ValueKey where
  hash k := hash (ptrAddrUnsafe k.value)

private structure ExprKey where
  expr : Expr

private unsafe instance : BEq ExprKey where
  beq a b := ptrEq a.expr b.expr

private unsafe instance : Hashable ExprKey where
  hash k := hash (ptrAddrUnsafe k.expr)

private structure PruneKey where
  env : Env
  mask : UInt64
  size : Nat

private unsafe instance : BEq PruneKey where
  beq a b := ptrEq a.env b.env && a.mask == b.mask && a.size == b.size

private unsafe instance : Hashable PruneKey where
  hash k := hash (ptrAddrUnsafe k.env, k.mask, k.size)

private structure ClosureKey where
  env : Env
  expr : Expr

private unsafe instance : BEq ClosureKey where
  beq a b := ptrEq a.env b.env && ptrEq a.expr b.expr

private unsafe instance : Hashable ClosureKey where
  hash k := hash (ptrAddrUnsafe k.env, ptrAddrUnsafe k.expr)

private structure State where
  unfolded : Std.HashMap (Name × List Level) Value := {}
  constTypes : Std.HashMap (Name × List Level × UInt64) Value := {}
  constHeads : Std.HashMap (Name × List Level × TransparencyMode) Value := {}
  unfoldHeads : Std.HashMap (Name × List Level) Value := {}
  rigidHeads : Std.HashMap RigidHead Value := {}
  mvarHeads : Std.HashMap MVarId Value := {}
  sorts : Std.HashMap Level Value := {}
  literals : Std.HashMap Literal Value := {}
  applications : Std.HashMap.Raw ApplyKey Value := ∅
  projections : Std.HashMap.Raw ProjectionKey Value := ∅
  forced : Std.HashMap Nat Value := {}
  convPos : Std.HashMap.Raw ConversionKey Unit := ∅
  convNeg : Std.HashMap.Raw ConversionKey Unit := ∅
  hasFreeVar : Std.HashMap.Raw ValueKey Bool := ∅
  hasExprMVar : Std.HashMap.Raw ValueKey Bool := ∅
  natLiterals : Std.HashMap.Raw ValueKey (Option Nat) := ∅
  emptyThunks : Std.HashMap.Raw ExprKey Value := ∅
  openThunks : Std.HashMap.Raw ClosureKey Value := ∅
  captures : Std.HashMap (Expr × Nat) UInt64 := {}
  prunedEnvs : Std.HashMap.Raw PruneKey Env := ∅
  quotedSyntax : Std.HashMap.Raw ValueKey Expr := ∅
  nextThunk : Nat := 0
  probeBudget : Option Nat := none
  allowProbe : Bool := false
  /-- Preserve the compiler's match annotations until their reduction guards have been checked. -/
  smartUnfolding : Bool := false

private abbrev M := StateRefT State MetaM

-- Keep the map's branching insertion outside the state update so the state record can be reused.
@[noinline] private def cacheInsert [BEq α] [Hashable α]
    (cache : Std.HashMap.Raw α β) (key : α) (value : β) : Std.HashMap.Raw α β :=
  cache.insert key value

private def minimizeEnv (env : Env) (expr : Expr) (offset := 0) : M Env := do
  let range := expr.looseBVarRange - offset
  if range == 0 then return .empty
  if range > 64 || env.isEmpty then return env
  let key := (expr, offset)
  let mask ← match (← get).captures[key]? with
    | some mask => pure mask
    | none => do
      let mut mask : UInt64 := 0
      for idx in expr.collectLooseBVars offset do
        mask := mask ||| (1 <<< idx.toUInt64)
      modify fun state => { state with captures := state.captures.insert key mask }
      pure mask
  let .mk values := env
  let size := min range values.size
  if size == values.size then
    let liveMask := 0xffffffffffffffff >>> (64 - size).toUInt64
    if mask &&& liveMask == liveMask then return env
  let key := { env, mask, size : PruneKey }
  if let some captured := unsafe (← get).prunedEnvs.get? key then return captured
  -- Keep holes so that captured values retain their de Bruijn indices.
  let mut captured : PersistentArray Value := .empty
  for i in [:size] do
    let idx := size - 1 - i
    let value := if mask &&& (1 <<< idx.toUInt64) != 0 then
      values.get! (values.size - 1 - idx)
    else
      .sort .zero
    captured := captured.push value
  let env := .mk captured
  modify fun state => { state with prunedEnvs := unsafe cacheInsert state.prunedEnvs key env }
  return env

private def sameValueImpl (a b : Value) : Bool := unsafe ptrEq a b

@[implemented_by sameValueImpl]
private def sameValue (_a _b : Value) : Bool := false

private def sameSpineImpl (a b : Spine) : Bool := unsafe ptrEq a b

@[implemented_by sameSpineImpl]
private def sameSpine (_a _b : Spine) : Bool := false

private def mkRigidHeadValue (head : RigidHead) : M Value := do
  if let some value := ( ← get).rigidHeads[head]? then return value
  let value := Value.rigid head .nil
  modify fun state => { state with rigidHeads := state.rigidHeads.insert head value }
  return value

private def mkUnfoldHeadValue (name : Name) (levels : List Level) : M Value := do
  let key := (name, levels)
  if let some value := ( ← get).unfoldHeads[key]? then return value
  let value := Value.unfold name levels .nil
  modify fun state => { state with unfoldHeads := state.unfoldHeads.insert key value }
  return value

private def mkMVarHeadValue (id : MVarId) : M Value := do
  if let some value := (← get).mvarHeads[id]? then return value
  let value := Value.mvar id .nil
  modify fun state => { state with mvarHeads := state.mvarHeads.insert id value }
  return value

private def mkSortValue (level : Level) : M Value := do
  if let some value := (← get).sorts[level]? then return value
  let value := Value.sort level
  modify fun state => { state with sorts := state.sorts.insert level value }
  return value

private def mkLitValue (literal : Literal) : M Value := do
  if let some value := (← get).literals[literal]? then return value
  let value := Value.lit literal
  modify fun state => { state with literals := state.literals.insert literal value }
  return value

private def delay (env : Env) (expr : Expr) : M Value := do
  match expr with
  | .bvar idx =>
    if let some value := env.get? idx then return value
  | .mvar id => return ← mkMVarHeadValue id
  | .sort level => return ← mkSortValue level
  | .lit literal => return ← mkLitValue literal
  | _ => pure ()
  let env ← minimizeEnv env expr
  if env.isEmpty then
    if let some value := unsafe (← get).emptyThunks.get? { expr } then
      return value
  else
    if let some value := unsafe (← get).openThunks.get? { env, expr } then
      return value
  let id := (← get).nextThunk
  let value := .thunk id env expr
  if env.isEmpty then
    modify fun state => {
      state with nextThunk := id + 1, emptyThunks := unsafe cacheInsert state.emptyThunks { expr } value }
  else
    modify fun state => {
      state with nextThunk := id + 1, openThunks := unsafe cacheInsert state.openThunks { env, expr } value }
  return value

private def evalConstCore (name : Name) (levels : List Level) : M Value := do
  if let some info ← getProjectionFnInfo? name then
    unless info.fromClass do return ← mkUnfoldHeadValue name levels
  let info ← getConstInfo name
  match info with
  | .ctorInfo _ => mkRigidHeadValue (.ctor name levels)
  | .recInfo _ => mkRigidHeadValue (.recursor name levels)
  | .quotInfo _ => mkRigidHeadValue (.quot name levels)
  | .inductInfo _ => mkRigidHeadValue (.inductive name levels)
  | .axiomInfo _ => mkRigidHeadValue (.axiom name levels)
  | .defnInfo _ | .thmInfo _ =>
    if (← getTransparency) != .all && (← isIrreducible name) then
      return ← mkRigidHeadValue (.axiom name levels)
    else
      return ← mkUnfoldHeadValue name levels
  | .opaqueInfo _ =>
    if (← getTransparency) == .all then
      return ← mkUnfoldHeadValue name levels
    else
      return ← mkRigidHeadValue (.axiom name levels)

private def evalConst (name : Name) (levels : List Level) : M Value := do
  let key := (name, levels, ← getTransparency)
  if let some value := (← get).constHeads[key]? then return value
  let value ← evalConstCore name levels
  modify fun state => { state with constHeads := state.constHeads.insert key value }
  return value

private def quoteHead : RigidHead → Expr
  | .looseBVar idx => .bvar idx
  | .fvar id => .fvar id
  | .axiom name levels
  | .ctor name levels
  | .recursor name levels
  | .quot name levels
  | .inductive name levels => .const name levels

set_option compiler.ignoreBorrowAnnotation true in
@[extern "lean_get_structural_rec_arg_pos"]
private opaque structuralRecArgPos? (name : Name) : CoreM (Option Nat)

mutual

private partial def eval (env : Env) : Expr → M Value
  | .bvar idx => match env.get? idx with
    | some value => return value
    | none => mkRigidHeadValue (.looseBVar idx)
  | .fvar id => do
    let decl ← id.getDecl
    match decl with
    | .ldecl (value := value) (nondep := false) .. =>
      let cfg ← getConfig
      let ctx ← read
      if decl.isImplementationDetail || cfg.zetaDelta || ctx.zetaDeltaSet.contains id then
        if ctx.trackZetaDelta then
          liftM <| addZetaDeltaFVarId id
        eval .empty value
      else
        mkRigidHeadValue (.fvar id)
    | _ => mkRigidHeadValue (.fvar id)
  | .mvar id => mkMVarHeadValue id
  | .sort level => mkSortValue level
  | .lit literal => mkLitValue literal
  | .const name levels => evalConst name levels
  | expr@(.mdata data body) => do
    if (← get).smartUnfolding &&
        (data.getBool `sunfoldMatch || data.getBool `sunfoldMatchAlt) then
      delay env expr
    else
      eval env body
  | .lam name domain body binderInfo =>
    return .lam name binderInfo (← delay env domain) (.mk (← minimizeEnv env body 1) body)
  | .forallE name domain body binderInfo =>
    return .pi name binderInfo (← delay env domain) (.mk (← minimizeEnv env body 1) body)
  | expr@(.app ..) => expr.withApp fun fn args => do evalApp env (← eval env fn) args
  | .letE name type value body nondep => do
    let type ← delay env type
    let value ← delay env value
    let cfg ← getConfig
    if (cfg.zeta && (!nondep || cfg.zetaHave)) || (cfg.zetaUnused && !body.hasLooseBVar 0) then
      eval (env.push value) body
    else
      return .letE name nondep type value (.mk (← minimizeEnv env body 1) body)
  | .proj typeName idx value => do project typeName idx (← eval env value)

private partial def evalApp (env : Env) (fn : Value) (args : Array Expr) : M Value := do
  match ← force fn with
  | .rigid head spine => return .rigid head (← evalSpine env spine args)
  | .unfold name levels spine => return .unfold name levels (← evalSpine env spine args)
  | .mvar id spine => return .mvar id (← evalSpine env spine args)
  | fn =>
    let mut value := fn
    for arg in args do
      value ← apply value (← delay env arg)
    return value

private partial def evalSpine (env : Env) (spine : Spine) (args : Array Expr) : M Spine := do
  let mut spine := spine
  for arg in args do
    spine := .app spine (← delay env arg)
  return spine

private partial def apply (fn arg : Value) : M Value := do
  let fn ← force fn
  let key := { beta := (← getConfig).beta, fn, arg : ApplyKey }
  if let some value := unsafe (← get).applications.get? key then return value
  let value ← applyCore fn arg
  modify fun state => { state with applications := unsafe cacheInsert state.applications key value }
  return value

private partial def applyCore (fn arg : Value) : M Value := do
  match fn with
  | .lam _ _ _ closure =>
    if (← getConfig).beta then
      applyClosure closure arg
    else
      return .app fn arg
  | .rigid head spine => return .rigid head (.app spine arg)
  | .unfold name levels spine => return .unfold name levels (.app spine arg)
  | .mvar id spine => return .mvar id (.app spine arg)
  | _ => return .app fn arg

private partial def applyClosure : Closure → Value → M Value
  | .mk env body, arg => eval (env.push arg) body

private partial def project (typeName : Name) (idx : Nat) (value : Value) : M Value := do
  let key := { typeName, idx, reduce := (← getConfig).proj != .no, value : ProjectionKey }
  if let some result := unsafe (← get).projections.get? key then return result
  let result ← projectCore typeName idx value
  modify fun state => { state with projections := unsafe cacheInsert state.projections key result }
  return result

private partial def projectCore (typeName : Name) (idx : Nat) (value : Value) : M Value := do
  if (← getConfig).proj == .no then
    return .proj typeName idx value
  let value ← force value
  match value with
  | .rigid (.ctor ctorName levels) spine =>
    if let some (.ctorInfo info) := (← getEnv).find? ctorName then
      if info.induct == typeName then
        if let some args := spine.toApps? then
          if let some field := args[info.numParams + idx]? then
            return field
    return .rigid (.ctor ctorName levels) (.proj spine typeName idx)
  | .rigid head spine => return .rigid head (.proj spine typeName idx)
  | .unfold name levels spine => return .unfold name levels (.proj spine typeName idx)
  | .mvar id spine => return .mvar id (.proj spine typeName idx)
  | .lit (.natVal 0) => project typeName idx (← evalConst ``Nat.zero [])
  | .lit (.natVal (n + 1)) =>
    project typeName idx (← apply (← evalConst ``Nat.succ []) (.lit (.natVal n)))
  | .lit (.strVal value) =>
    project typeName idx (← eval .empty (mkApp (mkConst ``String.ofList) (toExpr value.toList)))
  | _ => return .proj typeName idx value

private partial def reduceProjectionApp (name : Name) (spine : Spine) : M (Option Value) := do
  let some info ← getProjectionFnInfo? name | return none
  if info.fromClass then return none
  let some args := spine.toApps? | return none
  let some major := args[info.numParams]? | return none
  let some (.ctorInfo ctorInfo) := (← getEnv).find? info.ctorName | return none
  let mut result ← project ctorInfo.induct info.i (← force major)
  for arg in args[info.numParams + 1:] do
    result ← apply result arg
  return some result

private partial def force : Value → M Value
  | value@(.thunk id env expr) => do
    if (← get).smartUnfolding then
      if let .mdata data _ := expr then
        if data.getBool `sunfoldMatch || data.getBool `sunfoldMatchAlt then return value
    if let some value := (← get).forced[id]? then
      return ← force value
    let value ← force (← eval env expr)
    modify fun state => { state with forced := state.forced.insert id value }
    return value
  | value => return value

private partial def isNatTypeValue (value : Value) : M Bool := do
  match ← force value with
  | .rigid (.inductive name _) .nil => return name == ``Nat
  | _ => return false

private partial def isInstAddNatValue (value : Value) : M Bool := do
  match ← force value with
  | .unfold name _ .nil => return name == ``instAddNat
  | _ => return false

private partial def isInstHAddNatValue (value : Value) : M Bool := do
  match ← force value with
  | .unfold name _ spine =>
    unless name == ``instHAdd do return false
    let some args := spine.toApps? | return false
    unless args.size == 2 do return false
    return (← isNatTypeValue args[0]!) && (← isInstAddNatValue args[1]!)
  | _ => return false

private partial def isInstOfNatNatValue (value numeral : Value) : M Bool := do
  let .unfold name _ spine ← force value | return false
  unless name == ``instOfNatNat do return false
  let some args := spine.toApps? | return false
  let some instNumeral := args[0]? | return false
  match ← force instNumeral, ← force numeral with
  | .lit (.natVal lhs), .lit (.natVal rhs) => return lhs == rhs
  | _, _ => return false

private partial def applySpine (value : Value) : Spine → M Value
  | .nil => return value
  | .app prev arg => do apply (← applySpine value prev) arg
  | .proj prev typeName idx => do project typeName idx (← applySpine value prev)

private partial def definitionValue? (name : Name) (levels : List Level) (demand := false)
    (matcher := false) : M (Option Value) := do
  let transparency ← getTransparency
  let canUnfold := (← getUnfoldableConst? name).isSome
  let canUnfoldClassProjection ← (match transparency with
    | .instances | .implicit => do
      let info? ← getProjectionFnInfo? name
      pure <| info?.any fun info => info.fromClass
    | _ => pure false : M Bool)
  let auxiliary := (← getConfig).iota && isAuxRecursor (← getEnv) name
  unless canUnfold || canUnfoldClassProjection || matcher || auxiliary do
    unless demand && transparency == .all do return none
  if let some value := (← get).unfolded[(name, levels)]? then
    return some value
  let info ← getConstInfo name
  let some body := info.value? (allowOpaque := (← getTransparency) == .all) | return none
  if info.levelParams.length != levels.length then return none
  let value ← eval .empty (body.instantiateLevelParams info.levelParams levels)
  modify fun state => { state with unfolded := state.unfolded.insert (name, levels) value }
  return some value

private partial def unfoldValue : Value → M (Option Value)
  | .unfold name levels spine => do
    if let some value ← reduceProjectionApp name spine then return some value
    let matcher := (← getConfig).iota && (← getMatcherInfo? name).any (spine.length >= ·.arity)
    let some value ← definitionValue? name levels (matcher := matcher) | return none
    if matcher then return ← reduceMatcherValue? (← applySpine value spine)
    if let some smart ← smartDefinitionValue? name levels spine then return smart
    return some (← applySpine value spine)
  | _ => return none

private partial def unfoldValueDemand : Value → M (Option Value)
  | .unfold name levels spine => do
    if let some value ← reduceProjectionApp name spine then return some value
    let matcher := (← getConfig).iota && (← getMatcherInfo? name).any (spine.length >= ·.arity)
    let some value ← definitionValue? name levels (demand := true) (matcher := matcher) | return none
    if matcher then return ← reduceMatcherValue? (← applySpine value spine)
    if let some smart ← smartDefinitionValue? name levels spine then return smart
    return some (← applySpine value spine)
  | _ => return none

private partial def reduceMVar : Value → M (Option Value)
  | .mvar id spine => do
    let some assignment ← getExprMVarAssignment? id | return none
    return some (← applySpine (← eval .empty assignment) spine)
  | _ => return none

private partial def etaRecursorMajor? (info : RecursorVal) (args : Array Value) (major : Value) : M (Option (Name × Array Value)) := do
  match major with
  | .rigid .. | .unfold .. | .mvar .. => pure ()
  | _ => return none
  let induct := info.getMajorInduct
  let some rule := info.rules.head? | return none
  if info.k then
    if major matches .mvar .. then return none
    return some (rule.ctor, args[:info.numParams].toArray)
  unless ← useEtaStruct induct do return none
  unless isNonRecStructure (← getEnv) induct do return none
  let some (.inductInfo inductInfo) := (← getEnv).find? induct | return none
  let rec resultSort : Expr → Expr
    | .forallE _ _ body _ => resultSort body
    | type => type
  if resultSort inductInfo.type == .sort .zero then return none
  let mut ctorArgs := args[:info.numParams].toArray
  for idx in [:rule.nfields] do
    ctorArgs := ctorArgs.push (← project induct idx major)
  return some (rule.ctor, ctorArgs)

private partial def valueHasFreeVar (value : Value) : M Bool := do
  let value ← force value
  if let some result := unsafe (← get).hasFreeVar.get? { value } then return result
  let result ← match value with
    | .rigid (.looseBVar _) _ | .rigid (.fvar _) _ => pure true
    | .rigid _ spine | .unfold _ _ spine => spineHasFreeVar spine
    | value@(.mvar _ _) =>
      match ← reduceMVar value with
      | some value => valueHasFreeVar value
      | none => pure true
    | .sort _ | .lit _ => pure false
    | value@(.thunk ..) => valueHasFreeVar (← force value)
    | .app fn arg => valueHasFreeVar fn <||> valueHasFreeVar arg
    | .proj _ _ value => valueHasFreeVar value
    | .lam .. | .pi .. | .letE .. => pure true
  modify fun state => {
    state with hasFreeVar := unsafe cacheInsert state.hasFreeVar { value } result }
  return result

private partial def spineHasFreeVar : Spine → M Bool
  | .nil => return false
  | .app prev arg => spineHasFreeVar prev <||> valueHasFreeVar arg
  | .proj prev _ _ => spineHasFreeVar prev

private partial def directStuckMVar? (value : Value) : M (Option MVarId) := do
  let value ← force value
  match value with
  | .mvar id _ =>
    match ← reduceMVar value with
    | some value => directStuckMVar? value
    | none => return some id
  | _ => return none

private partial def synthClassProjection? (value : Value) : M Bool := do
  let value ← force value
  let (name, spine) ← match value with
    | .unfold name _ spine => pure (name, spine)
    | .rigid (.axiom name _) spine => pure (name, spine)
    | _ => return false
  let some info ← getProjectionFnInfo? name | return false
  unless info.fromClass do return false
  let some args := spine.toApps? | return false
  let some major := args[info.numParams]? | return false
  let some id ← directStuckMVar? major | return false
  Meta.synthPending id

private partial def reduceNatOverloadCore (name : Name) (spine : Spine) : M (Option Value) := do
  let some args := spine.toApps? | return none
  if name == ``OfNat.ofNat then
    unless args.size == 3 do return none
    if (← isNatTypeValue args[0]!) && (← isInstOfNatNatValue args[2]! args[1]!) then
      return some args[1]!
  if name == ``HAdd.hAdd then
    unless args.size == 6 do return none
    if (← isNatTypeValue args[0]!) && (← isNatTypeValue args[1]!) &&
        (← isNatTypeValue args[2]!) && (← isInstHAddNatValue args[3]!) then
      return some (← apply (← apply (← evalConst ``Nat.add []) args[4]!) args[5]!)
  return none

private partial def reduceNatOverload : Value → M (Option Value)
  | .unfold name _ spine => reduceNatOverloadCore name spine
  | .rigid (.axiom name _) spine => reduceNatOverloadCore name spine
  | _ => return none

private partial def natLiteral? (value : Value) : M (Option Nat) := do
  let value ← force value
  if let some result := unsafe (← get).natLiterals.get? { value } then return result
  if let some value ← reduceNatOverload value then
    return ← natLiteral? value
  if ← synthClassProjection? value then
    return ← natLiteral? value
  if ← valueHasFreeVar value then return none
  let result ← match ← exposeHead value (demand := true) with
    | .lit (.natVal value) => pure (some value)
    | .rigid (.ctor name _) .nil =>
      pure <| if name == ``Nat.zero then some 0 else none
    | .rigid (.ctor name _) (.app .nil pred) =>
      if name == ``Nat.succ then
        return (← natLiteral? pred).map (fun value => value + 1)
      else
        pure none
    | _ => pure none
  modify fun state => {
    state with natLiterals := unsafe cacheInsert state.natLiterals { value } result }
  return result

private partial def reduceNatAddCore (name : Name) (spine : Spine) : M (Option Value) := do
  unless name == ``Nat.add do return none
  let some args := spine.toApps? | return none
  let some lhs := args[0]? | return none
  let some rhs := args[1]? | return none
  let some offset ← natLiteral? rhs | return none
  let mut result := lhs
  if offset > 0 then
    if offset > 1 then
      let add ← eval .empty (mkNatAdd (mkNatLit 0) (mkNatLit 0)).appFn!.appFn!
      result ← apply (← apply add lhs) (← eval .empty (mkNatLit (offset - 1)))
    result ← apply (← evalConst ``Nat.succ []) result
  for arg in args[2:] do
    result ← apply result arg
  return some result

private partial def reduceNatAdd : Value → M (Option Value)
  | .unfold name _ spine => reduceNatAddCore name spine
  | .rigid (.axiom name _) spine => reduceNatAddCore name spine
  | _ => return none

private partial def reduceNatClosedCore (name : Name) (spine : Spine) : M (Option Value) := do
  unless name == ``Nat.succ || name == ``Nat.add || name == ``Nat.sub || name == ``Nat.mul ||
      name == ``Nat.pow || name == ``Nat.mod || name == ``Nat.div || name == ``Nat.gcd ||
      name == ``Nat.land || name == ``Nat.lor || name == ``Nat.xor || name == ``Nat.shiftLeft ||
      name == ``Nat.shiftRight || name == ``Nat.beq || name == ``Nat.ble ||
      name == ``Nat.div.go || name == ``Nat.modCore.go do
    return none
  let some args := spine.toApps? | return none
  if name == ``Nat.div.go || name == ``Nat.modCore.go then
    let some y := args[0]? | return none
    let some x := args[3]? | return none
    let some y ← natLiteral? y | return none
    let some x ← natLiteral? x | return none
    return some (.lit (.natVal (if name == ``Nat.div.go then x / y else x % y)))
  if name == ``Nat.succ then
      let some x := args[0]? | return none
      let some x ← natLiteral? x | return none
      return some (.lit (.natVal (x + 1)))
  let some x := args[0]? | return none
  let some y := args[1]? | return none
  let some x ← natLiteral? x | return none
  let some y ← natLiteral? y | return none
  if name == ``Nat.add then return some (.lit (.natVal (x + y)))
  if name == ``Nat.sub then return some (.lit (.natVal (x - y)))
  if name == ``Nat.mul then return some (.lit (.natVal (x * y)))
  if name == ``Nat.pow then return some (.lit (.natVal (Nat.pow x y)))
  if name == ``Nat.mod then return some (.lit (.natVal (x % y)))
  if name == ``Nat.div then return some (.lit (.natVal (x / y)))
  if name == ``Nat.gcd then return some (.lit (.natVal (Nat.gcd x y)))
  if name == ``Nat.land then return some (.lit (.natVal (Nat.land x y)))
  if name == ``Nat.lor then return some (.lit (.natVal (Nat.lor x y)))
  if name == ``Nat.xor then return some (.lit (.natVal (Nat.xor x y)))
  if name == ``Nat.shiftLeft then return some (.lit (.natVal (Nat.shiftLeft x y)))
  if name == ``Nat.shiftRight then return some (.lit (.natVal (Nat.shiftRight x y)))
  if name == ``Nat.beq then return some (← evalConst (if x == y then ``Bool.true else ``Bool.false) [])
  if name == ``Nat.ble then return some (← evalConst (if x <= y then ``Bool.true else ``Bool.false) [])
  return none

private partial def reduceNatClosed : Value → M (Option Value)
  | .unfold name _ spine => reduceNatClosedCore name spine
  | .rigid (.axiom name _) spine => reduceNatClosedCore name spine
  | _ => return none

private partial def reduceNatExtension (value : Value) : M (Option Value) := do
  if let some value ← reduceNatOverload value then
    if let some result ← reduceNatClosed value then return some result
    if let some result ← reduceNatAdd value then return some result
    return some value
  if let some value ← reduceNatClosed value then return some value
  reduceNatAdd value

private partial def expandStringLit (value : String) : M Value := do
  exposeHead (← eval .empty (mkApp (mkConst ``String.ofList) (toExpr value.toList)))

private partial def reduceStringExtension : Value → M (Option Value)
  | .unfold name _ spine => do
    unless name == ``String.toList do return none
    let some args := spine.toApps? | return none
    let some string := args[0]? | return none
    match ← force string with
    | .lit (.strVal value) => return some (← eval .empty (toExpr value.toList))
    | .unfold ofListName _ ofListSpine =>
      unless ofListName == ``String.ofList do return none
      let some ofListArgs := ofListSpine.toApps? | return none
      return ofListArgs[0]?
    | _ => return none
  | _ => return none

private partial def reduceRecursor (name : Name) (levels : List Level) (spine : Spine)
    (demand := false) : M (Option Value) := do
  unless (← getConfig).iota do return none
  let some args := spine.toApps? | return none
  let some (.recInfo info) := (← getEnv).find? name | return none
  let majorIdx := info.getMajorIdx
  let some major := args[majorIdx]? | return none
  let major ← exposeHead major demand
  let major ← match ← directStuckMVar? major with
    | some id => do
      if ← Meta.synthPending id then
        modify fun state => { state with convPos := ∅, convNeg := ∅, hasFreeVar := ∅, natLiterals := ∅ }
        exposeHead major demand
      else
        pure major
    | none => pure major
  let major ← match major with
    | .lit (.strVal value) => expandStringLit value
    | major => pure major
  let ctor? := match major with
    | .rigid (.ctor ctorName _) ctorSpine =>
      ctorSpine.toApps?.map fun ctorArgs => (ctorName, ctorArgs)
    | .lit (.natVal 0) => some (``Nat.zero, #[])
    | .lit (.natVal (n + 1)) => some (``Nat.succ, #[.lit (.natVal n)])
    | _ => none
  let ctor? ← match ctor? with
    | some ctor => pure (some ctor)
    | none => etaRecursorMajor? info args major
  let some (ctorName, ctorArgs) := ctor? | return none
  let some rule := info.rules.find? fun rule => rule.ctor == ctorName | return none
  if info.levelParams.length != levels.length then return none
  let mut result ← eval .empty (rule.rhs.instantiateLevelParams info.levelParams levels)
  for arg in args[:info.numParams + info.numMotives + info.numMinors] do
    result ← apply result arg
  let numExtra := ctorArgs.size - rule.nfields
  for arg in ctorArgs[numExtra:] do
    result ← apply result arg
  for arg in args[majorIdx + 1:] do
    result ← apply result arg
  return some result

private partial def reduceQuot (name : Name) (spine : Spine) (demand := false) : M (Option Value) := do
  unless (← getConfig).iota do return none
  let some args := spine.toApps? | return none
  let env ← getEnv
  let some (.quotInfo info) := env.find? name | return none
  let (majorIdx, restIdx) ← match info.kind with
    | .lift => pure (5, 6)
    | .ind => pure (4, 5)
    | _ => return none
  let some major := args[majorIdx]? | return none
  let major ← exposeHead major demand
  let .rigid (.quot ctorName _) ctorSpine := major | return none
  let some (.quotInfo ctorInfo) := env.find? ctorName | return none
  match ctorInfo.kind with
  | .ctor => pure ()
  | _ => return none
  let some ctorArgs := ctorSpine.toApps? | return none
  let some arg := ctorArgs[2]? | return none
  let some fn := args[3]? | return none
  let mut result ← apply fn arg
  for arg in args[restIdx:] do
    result ← apply result arg
  return some result

private partial def reduceRecursorSpine (name : Name) (levels : List Level) (spine : Spine)
    (demand := false) : M (Option Value) := do
  if let some value ← reduceRecursor name levels spine demand then
    return some value
  match spine with
  | .nil => return none
  | .app prev arg =>
    let some value ← reduceRecursorSpine name levels prev demand | return none
    return some (← apply value arg)
  | .proj prev typeName idx =>
    let some value ← reduceRecursorSpine name levels prev demand | return none
    return some (← project typeName idx value)

private partial def reduceQuotSpine (name : Name) (spine : Spine) (demand := false) : M (Option Value) := do
  if let some value ← reduceQuot name spine demand then
    return some value
  match spine with
  | .nil => return none
  | .app prev arg =>
    let some value ← reduceQuotSpine name prev demand | return none
    return some (← apply value arg)
  | .proj prev typeName idx =>
    let some value ← reduceQuotSpine name prev demand | return none
    return some (← project typeName idx value)

private partial def reduceIota (value : Value) (demand := false) : M (Option Value) :=
  match value with
  | .rigid (.recursor name levels) spine => reduceRecursorSpine name levels spine demand
  | .rigid (.quot name _) spine => reduceQuotSpine name spine demand
  | _ => return none

private partial def exposeHead (value : Value) (demand := false) : M Value := do
  let value ← force value
  match value with
  | .unfold .. | .mvar ..
  | .rigid (.axiom ..) _ | .rigid (.recursor ..) _ | .rigid (.quot ..) _ => pure ()
  | _ => return value
  if let some value ← reduceMVar value then
    exposeHead value demand
  else if ← synthClassProjection? value then
    exposeHead value demand
  else if let some value ← reduceStringExtension value then
    exposeHead value demand
  else if let some value ← reduceNatExtension value then
    exposeHead value demand
  else if let some value ← if demand then unfoldValueDemand value else unfoldValue value then
    exposeHead value demand
  else if let some value ← reduceIota value demand then
    exposeHead value demand
  else
    return value

private partial def reduceMatcherValue? (value : Value) : M (Option Value) := do
  let value ← force value
  match value with
  | .rigid (.recursor ..) _ | .rigid (.quot ..) _ => reduceIota value (demand := true)
  | .unfold name _ _ =>
    if isAuxRecursor (← getEnv) name then
      let some value ← unfoldValueDemand value | return none
      reduceMatcherValue? value
    else
      return some value
  | _ => return some value

private partial def smartMatchResult? (value : Value) : M (Option Value) := do
  match value with
  | .thunk _ env (.mdata data body) =>
    if data.getBool `sunfoldMatchAlt then
      return some (← delay env body)
    else if data.getBool `sunfoldMatch then
      smartValue? value
    else
      return none
  | .app fn arg =>
    let some fn ← smartMatchResult? fn | return none
    let some arg ← smartValue? arg | return none
    return some (← apply fn arg)
  | .proj name idx value =>
    let some value ← smartMatchResult? value | return none
    return some (← project name idx value)
  | _ => return none

private partial def smartValue? (value : Value) : M (Option Value) := do
  match ← force value with
  | .thunk _ env (.mdata data body) =>
    if data.getBool `sunfoldMatchAlt then
      return some (← delay env body)
    else if data.getBool `sunfoldMatch then
      let result ← withCanUnfoldAtMatcherPred <| exposeHead (← eval env body) (demand := true)
      let result ← smartMatchResult? result
      if result.isNone then trace[Meta.isDefEq.closure] "blocked smart match: {body}"
      return result
    else
      return none
  | .rigid head spine =>
    let some spine ← smartSpine? spine | return none
    return some (.rigid head spine)
  | .unfold name levels spine =>
    let some spine ← smartSpine? spine | return none
    return some (.unfold name levels spine)
  | .mvar id spine =>
    let some spine ← smartSpine? spine | return none
    return some (.mvar id spine)
  | .app fn arg =>
    let some fn ← smartValue? fn | return none
    let some arg ← smartValue? arg | return none
    return some (← apply fn arg)
  | .proj name idx value =>
    let some value ← smartValue? value | return none
    return some (← project name idx value)
  | .lam name binderInfo domain body =>
    let domainExpr ← quoteSyntax domain
    withLocalDecl name binderInfo domainExpr fun fvar => do
      let var := Value.rigid (.fvar fvar.fvarId!) .nil
      let some body ← smartValue? (← applyClosure body var) | return none
      let expr ← mkLambdaFVars #[fvar] (← quoteSyntax body)
      return some (← eval .empty expr)
  | .letE name nondep type value body =>
    let some value ← smartValue? value | return none
    withLetDecl name (← quoteSyntax type) (← quoteSyntax value) (nondep := nondep) fun fvar => do
      let var := Value.rigid (.fvar fvar.fvarId!) .nil
      let some body ← smartValue? (← applyClosure body var) | return none
      let expr ← mkLetFVars (usedLetOnly := false) (generalizeNondepLet := false) #[fvar]
        (← quoteSyntax body)
      return some (← eval .empty expr)
  | value => return some value

private partial def smartSpine? : Spine → M (Option Spine)
  | .nil => return some .nil
  | .app prev arg => do
    let some prev ← smartSpine? prev | return none
    let some arg ← smartValue? arg | return none
    return some (.app prev arg)
  | .proj prev name idx => do
    let some prev ← smartSpine? prev | return none
    return some (.proj prev name idx)

private partial def smartDefinitionValue? (name : Name) (levels : List Level)
    (spine : Spine) : M (Option (Option Value)) := do
  unless (← getOptions).getBool `smartUnfolding true do return none
  let some (.defnInfo info) := (← getEnv).find? (skipRealize := true) (name.str "_sunfold")
    | return none
  let some args := spine.toApps? | do
    match spine with
    | .proj prev typeName idx =>
      let some (some value) ← smartDefinitionValue? name levels prev | return some none
      return some (some (← project typeName idx value))
    | .app prev arg =>
      let some (some value) ← smartDefinitionValue? name levels prev | return some none
      return some (some (← apply value arg))
    | .nil => return some none
  let rec arity : Expr → Nat
    | .lam _ _ body _ => arity body + 1
    | _ => 0
  unless args.size >= arity info.value && info.levelParams.length == levels.length do
    return some none
  if let some idx ← structuralRecArgPos? name then
    let some major := args[idx]? | return some none
    let major ← withCanUnfoldAtMatcherPred <| exposeHead major (demand := true)
    unless major matches .rigid (.ctor ..) _ | .lit .. do return some none
  let smartUnfolding := (← get).smartUnfolding
  modify fun state => { state with smartUnfolding := true, forced := {}, applications := ∅, projections := ∅ }
  try
    let value ← eval .empty (info.value.instantiateLevelParams info.levelParams levels)
    let result ← smartValue? (← applySpine value spine)
    if result.isNone then trace[Meta.isDefEq.closure] "blocked smart definition: {name}"
    return some result
  finally
    modify fun state => { state with smartUnfolding, forced := {}, applications := ∅, projections := ∅ }

private partial def quote (value : Value) : M Expr := do
  let value ← force value
  match value with
  | .rigid head spine => quoteSpine (quoteHead head) spine
  | .unfold name levels spine => quoteSpine (.const name levels) spine
  | .mvar id spine => quoteSpine (.mvar id) spine
  | .sort level => return .sort level
  | .lit literal => return .lit literal
  | value@(.thunk ..) => quote (← force value)
  | .app fn arg => return .app (← quote fn) (← quote arg)
  | .proj typeName idx value => return .proj typeName idx (← quote value)
  | .lam name binderInfo domain body => do
    let domain ← quote domain
    withLocalDecl name binderInfo domain fun fvar => do
      let body ← quote (← applyClosure body (.rigid (.fvar fvar.fvarId!) .nil))
      mkLambdaFVars #[fvar] body
  | .pi name binderInfo domain body => do
    let domain ← quote domain
    withLocalDecl name binderInfo domain fun fvar => do
      let body ← quote (← applyClosure body (.rigid (.fvar fvar.fvarId!) .nil))
      mkForallFVars #[fvar] body
  | .letE name nondep type value body => do
    let type ← quote type
    let value ← quote value
    withLetDecl name type value (nondep := nondep) fun fvar => do
      let body ← quote (← applyClosure body (.rigid (.fvar fvar.fvarId!) .nil))
      mkLetFVars (usedLetOnly := false) (generalizeNondepLet := false) #[fvar] body

private partial def quoteSpine (head : Expr) : Spine → M Expr
  | .nil => return head
  | .app prev arg => return .app (← quoteSpine head prev) (← quote arg)
  | .proj prev typeName idx => return .proj typeName idx (← quoteSpine head prev)



private partial def quoteSyntax (value : Value) : M Expr := do
  if let some expr := unsafe (← get).quotedSyntax.get? { value } then return expr
  let expr ← quoteSyntaxCore value
  modify fun state => { state with quotedSyntax := unsafe cacheInsert state.quotedSyntax { value } expr }
  return expr

private partial def quoteSyntaxCore (value : Value) : M Expr := do
  match value with
  | .thunk _ env expr => quoteEnvSyntax env expr
  | .rigid head spine => quoteSyntaxSpine (quoteHead head) spine
  | .unfold name levels spine => quoteSyntaxSpine (.const name levels) spine
  | .mvar id spine => quoteSyntaxSpine (.mvar id) spine
  | .sort level => return .sort level
  | .lit literal => return .lit literal
  | .app fn arg => return .app (← quoteSyntax fn) (← quoteSyntax arg)
  | .proj typeName idx value => return .proj typeName idx (← quoteSyntax value)
  | .lam name binderInfo domain body => do
    return .lam name (← quoteSyntax domain) (← quoteClosureSyntax body) binderInfo
  | .pi name binderInfo domain body => do
    return .forallE name (← quoteSyntax domain) (← quoteClosureSyntax body) binderInfo
  | .letE name nondep type value body => do
    return .letE name (← quoteSyntax type) (← quoteSyntax value) (← quoteClosureSyntax body) nondep

private partial def quoteEnvSyntax (env : Env) (expr : Expr) : M Expr := do
  if env.isEmpty || !expr.hasLooseBVars then return expr
  let .mk values := env
  let mut subst := Array.mkEmpty values.size
  for i in [:values.size] do
    subst := subst.push (← quoteSyntax (values.get! i))
  return expr.instantiateRev subst

private partial def quoteClosureSyntax : Closure → M Expr
  | .mk env body => do
    -- Protect the closure's argument while substituting its captured environment.
    let binder := .lam .anonymous (.sort .zero) body .default
    return (← quoteEnvSyntax env binder).bindingBody!

private partial def quoteSyntaxSpine (head : Expr) : Spine → M Expr
  | .nil => return head
  | .app prev arg => return .app (← quoteSyntaxSpine head prev) (← quoteSyntax arg)
  | .proj prev typeName idx =>
    return .proj typeName idx (← quoteSyntaxSpine head prev)

end

private def levelListDefEq : List Level → List Level → M Bool
  | [], [] => return true
  | u :: us, v :: vs => do
    unless ← isLevelDefEqAux u v do return false
    levelListDefEq us vs
  | _, _ => return false

private def rigidHeadMatches : RigidHead → RigidHead → Bool
  | .looseBVar i, .looseBVar j => i == j
  | .fvar i, .fvar j => i == j
  | .axiom n us, .axiom m vs
  | .ctor n us, .ctor m vs
  | .recursor n us, .recursor m vs
  | .quot n us, .quot m vs
  | .inductive n us, .inductive m vs => n == m && us.length == vs.length
  | _, _ => false

private def rigidHeadLevelsDefEq : RigidHead → RigidHead → M Bool
  | .axiom _ us, .axiom _ vs
  | .ctor _ us, .ctor _ vs
  | .recursor _ us, .recursor _ vs
  | .quot _ us, .quot _ vs
  | .inductive _ us, .inductive _ vs => levelListDefEq us vs
  | _, _ => return true


private def assignment (callbacks : Callbacks) (lhs rhs : Value) : M Bool := do
  modify fun state => { state with convPos := ∅, convNeg := ∅ }
  let result ← callbacks.assign (← quote lhs) (← quoteSyntax rhs)
  modify fun state => { state with convPos := ∅, convNeg := ∅ }
  return result

private def onFailure (callbacks : Callbacks) (lhs rhs : Value) : M Bool := do
  let some callback := callbacks.onFailure | return false
  modify fun state => { state with convPos := ∅, convNeg := ∅ }
  let result ← callback (← quoteSyntax lhs) (← quoteSyntax rhs)
  modify fun state => { state with convPos := ∅, convNeg := ∅ }
  return result

private def constType (name : Name) (levels : List Level) : M Value := do
  let key := (name, levels, (← read).configKey)
  if let some type := (← get).constTypes[key]? then return type
  let info ← getConstInfo name
  let type ← eval .empty <| if info.levelParams.length != levels.length then info.type
    else info.type.instantiateLevelParams info.levelParams levels
  modify fun state => { state with constTypes := state.constTypes.insert key type }
  return type

private def applyType (type arg : Value) : M (Option Value) := do
  match ← exposeHead type with
  | .pi _ _ _ body => return some (← applyClosure body arg)
  | _ => return none

private def projectionType? (typeName : Name) (idx : Nat) (value type : Value) : M (Option Value) := do
  let .rigid (.inductive name levels) spine ← exposeHead type | return none
  unless name == typeName do return none
  let some typeArgs := spine.toApps? | return none
  let some structInfo := getStructureInfo? (← getEnv) typeName | return none
  let some projName := structInfo.getProjFn? idx | return none
  let some projInfo := (← getEnv).getProjectionFnInfo? projName | return none
  let mut type ← constType projName levels
  for arg in typeArgs[:projInfo.numParams] do
    let some next ← applyType type arg | return none
    type := next
  applyType type value

private def headType? : RigidHead → M (Option Value)
  | .looseBVar _ => return none
  | .fvar id => return some (← eval .empty (← id.getType))
  | .axiom name levels
  | .ctor name levels
  | .recursor name levels
  | .quot name levels
  | .inductive name levels => return some (← constType name levels)

private partial def spineType? (head type : Value) : Spine → M (Option Value)
  | .nil => return some type
  | .app prev arg => do
    let some type ← spineType? head type prev | return none
    applyType type arg
  | .proj prev typeName idx => do
    let some type ← spineType? head type prev | return none
    projectionType? typeName idx (← applySpine head prev) type

private partial def valueType? (value : Value) : M (Option Value) := do
  let value ← force value
  match value with
  | .rigid head spine =>
    let some type ← headType? head | return none
    spineType? (.rigid head .nil) type spine
  | .unfold name levels spine =>
    spineType? (.unfold name levels .nil) (← constType name levels) spine
  | .mvar id spine =>
    spineType? (.mvar id .nil) (← eval .empty (← id.getDecl).type) spine
  | .sort level => return some (.sort (.succ level))
  | .lit (.natVal _) => return some (← evalConst ``Nat [])
  | .lit (.strVal _) => return some (← evalConst ``String [])
  | .app fn arg =>
    let some fnType ← valueType? fn | return none
    match ← exposeHead fnType with
    | .pi _ _ _ body => return some (← applyClosure body arg)
    | _ => return none
  | .letE _ _ _ value body => valueType? (← applyClosure body value)
  | _ => return none

private partial def isPropType (type : Value) : M Bool := do
  match ← force type with
  | .pi name binderInfo domain body =>
    let domainExpr ← quote domain
    withLocalDecl name binderInfo domainExpr fun fvar => do
      isPropType (← applyClosure body (.rigid (.fvar fvar.fvarId!) .nil))
  | type =>
    let some typeType ← valueType? type | return false
    match ← exposeHead typeType with
    | .sort level => return (← instantiateLevelMVars level).isAlwaysZero
    | _ => return false

private structure SpineArg where
  binderInfo : BinderInfo
  isProp : Bool
  ignorable : Bool
  higherOrderOutParam : Bool
  dependsOnHigherOrderOutParam : Bool
  lhs : Value
  rhs : Value
  deriving Inhabited

private structure BinderSchedule where
  higherOrderOutParam : Bool
  dependsOnHigherOrderOutParam : Bool
  deriving Inhabited

private def binderSchedules (type : Expr) : Array BinderSchedule := Id.run do
  let mut type := type
  let mut schedules := #[]
  let mut higherParams : Array Nat := #[]
  while let .forallE _ domain body _ := type do
    let higherOrderOutParam :=
      domain.getAppFn.isConstOf ``outParam && domain.getAppArgs.back?.any (·.isForall)
    let dependsOnHigherOrderOutParam := higherParams.any fun idx =>
      domain.hasLooseBVar (schedules.size - 1 - idx)
    if higherOrderOutParam then higherParams := higherParams.push schedules.size
    schedules := schedules.push { higherOrderOutParam, dependsOnHigherOrderOutParam }
    type := body
  return schedules

private def absentArgs (name : Name) : M (Array Bool) := do
  if (← getTransparency) == .none then return #[]
  let some info ← getUnfoldableConst? name | return #[]
  let some value := info.value? (allowOpaque := (← getTransparency) == .all) | return #[]
  let rec lambdaBody : Expr → Nat → Expr × Nat
    | .lam _ _ body _, arity => lambdaBody body (arity + 1)
    | body, arity => (body, arity)
  let (body, arity) := lambdaBody value 0
  let mut result := Array.replicate arity false
  let mut type := info.type
  for i in [:arity] do
    let .forallE _ _ rest _ := type | break
    if !body.hasLooseBVar (arity - 1 - i) && !rest.hasLooseBVar 0 then
      result := result.set! i true
    type := rest
  return result

private def headAbsentArgs : RigidHead → M (Array Bool)
  | .looseBVar _ | .fvar _ => return #[]
  | .axiom name _
  | .ctor name _
  | .recursor name _
  | .quot name _
  | .inductive name _ => absentArgs name

private partial def isEtaAssignableMVar (value : Value) (vars : Array FVarId := #[]) : M Bool := do
  match ← force value with
  | .mvar id spine =>
    let some args := spine.toApps? | return false
    unless args.size == vars.size do return false
    for h : i in [:args.size] do
      let .rigid (.fvar id) .nil ← force args[i] | return false
      unless id == vars[i]! do return false
    return !(← id.isReadOnlyOrSyntheticOpaque) && !(← id.isAssigned)
  | .lam name binderInfo domain body =>
    withLocalDecl name binderInfo (← quoteSyntax domain) fun fvar => do
      let var := Value.rigid (.fvar fvar.fvarId!) .nil
      isEtaAssignableMVar (← applyClosure body var) (vars.push fvar.fvarId!)
  | _ => return false

private partial def isAbstractedAssignableMVar (value : Value) : M Bool := do
  match ← force value with
  | .mvar id spine =>
    return spine.toApps?.isSome && !(← id.isReadOnlyOrSyntheticOpaque) && !(← id.isAssigned)
  | .app fn _ => isAbstractedAssignableMVar fn
  | .lam name binderInfo domain body =>
    withLocalDecl name binderInfo (← quoteSyntax domain) fun fvar => do
      isAbstractedAssignableMVar (← applyClosure body (.rigid (.fvar fvar.fvarId!) .nil))
  | _ => return false

private partial def stuckMVar? (value : Value) : M (Option MVarId) := do
  let value ← force value
  match value with
  | .mvar id _ =>
    match ← reduceMVar value with
    | some value => stuckMVar? value
    | none => return some id
  | .unfold name _ spine
  | .rigid (.axiom name _) spine =>
    let some args := spine.toApps? | return none
    if let some info ← getProjectionFnInfo? name then
      if info.fromClass then
        if let some major := args[info.numParams]? then
          return ← stuckMVar? major
    else if let some info ← getAuxParentProjectionInfo? name then
      if info.fromClass then
        if let some major := args[info.numParams]? then
          return ← stuckMVar? major
    return none
  | .app fn _ => stuckMVar? fn
  | .proj _ _ value => stuckMVar? value
  | _ => return none

private def synthPendingMVar (value : Value) : M Unit := do
  if let some id ← stuckMVar? value then
    discard <| Meta.synthPending id

private def checkpoint (action : M Bool) : M Bool := do
  let probeBudget := (← get).probeBudget
  let metaState ← liftM Meta.saveState
  liftM <| Meta.modifyDefEqTransientCache fun _ => {}
  try
    let result ← action
    unless result do
      liftM metaState.restore
      modify fun state => {
        state with
          convPos := ∅
          convNeg := ∅
          probeBudget }
    return result
  catch ex =>
    liftM metaState.restore
    modify fun state => {
      state with
        convPos := ∅
        convNeg := ∅
        probeBudget }
    throw ex

private def spineThenLevels (spine levels : M Bool) : M Bool := checkpoint do
  unless ← spine do return false
  levels

private def withInferConfig (x : M α) : M α :=
  fun state => withInferTypeConfig (x state)

private def withImplicitConfig (x : M α) : M α := do
  unless (← getOptions).getBool `backward.isDefEq.respectTransparency true do
    return ← withInferConfig x
  withAtLeastTransparency .implicit do
    let cfg ← getConfig
    if cfg.beta && cfg.iota && cfg.zeta && cfg.zetaHave && cfg.zetaDelta &&
        cfg.proj == .yesWithDelta then
      x
    else
      withConfig (fun cfg => { cfg with beta := true, iota := true, zeta := true, zetaHave := true, zetaDelta := true, proj := .yesWithDelta }) x

private partial def refreshMVars (value : Value) : M Value := do
  let value ← force value
  match ← reduceMVar value with
  | some value => refreshMVars value
  | none => return value

private def projectionView? : Value → Option (Name × Nat × Value)
  | .rigid head (.proj spine typeName idx) => some (typeName, idx, .rigid head spine)
  | .unfold name levels (.proj spine typeName idx) =>
    some (typeName, idx, .unfold name levels spine)
  | .mvar id (.proj spine typeName idx) => some (typeName, idx, .mvar id spine)
  | .proj typeName idx value => some (typeName, idx, value)
  | _ => none

private def applicationView? : Value → Option (Value × Value)
  | .rigid head (.app spine arg) => some (.rigid head spine, arg)
  | .unfold name levels (.app spine arg) => some (.unfold name levels spine, arg)
  | .mvar id (.app spine arg) => some (.mvar id spine, arg)
  | .app fn arg => some (fn, arg)
  | _ => none

private def isHigherOrderOutParam (domain : Value) : M Bool := do
  let (name, spine) ← match ← force domain with
    | .unfold name _ spine => pure (name, spine)
    | .rigid (.axiom name _) spine => pure (name, spine)
    | _ => return false
  unless name == ``outParam do return false
  let some args := spine.toApps? | return false
  let some type := args.back? | return false
  match ← exposeHead type with
  | .pi .. => return true
  | _ => return false

private structure SpineParam where
  binderInfo : BinderInfo
  isProp : Bool
  higherOrderOutParam : Bool
  dependsOnHigherOrderOutParam : Bool
  deriving Inhabited

private structure SpineSignature where
  params? : Option (Array SpineParam)
  deriving TypeName

private structure SignatureKey where
  name : Name
  levels : List Level
  nargs : Nat
  configKey : UInt64
  deriving BEq, Hashable, TypeName

private partial def propStatus (type : Value) : M LBool := do
  match ← force type with
  | .pi name binderInfo domain body =>
    withLocalDecl name binderInfo (← quoteSyntax domain) fun fvar => do
      propStatus (← applyClosure body (.rigid (.fvar fvar.fvarId!) .nil))
  | type =>
    let some typeType ← valueType? type | return .undef
    let .sort level ← exposeHead typeType | return .undef
    let level ← instantiateLevelMVars level
    if level.isAlwaysZero then return .true
    if level.isNeverZero then return .false
    return .undef

private partial def signatureParams (type : Value) (schedules : Array BinderSchedule)
    (nargs : Nat) (params : Array SpineParam := #[]) : M (Option (Array SpineParam)) := do
  if params.size == nargs then return some params
  let .pi name binderInfo domain body ← exposeHead type | return none
  let status ← propStatus domain
  if status == .undef then return none
  let schedule? := schedules[params.size]?
  let higherOrderOutParam ← match schedule? with
    | some schedule => pure schedule.higherOrderOutParam
    | none => isHigherOrderOutParam domain
  let params := params.push {
    binderInfo
    isProp := status == .true
    higherOrderOutParam
    dependsOnHigherOrderOutParam := !binderInfo.isInstImplicit &&
      schedule?.any (·.dependsOnHigherOrderOutParam)
  }
  if params.size == nargs then return some params
  withLocalDecl name binderInfo (← quoteSyntax domain) fun fvar => do
    signatureParams (← applyClosure body (.rigid (.fvar fvar.fvarId!) .nil)) schedules nargs params

private def computeSignature (name : Name) (levels : List Level) (nargs : Nat)
    (config : Config) : MetaM SpineSignature :=
  withConfig (fun _ => config) <| StateRefT'.run' (s := {}) do
    let info ← getConstInfo name
    let type ← constType name levels
    return { params? := ← signatureParams type (binderSchedules info.type) nargs }

private def constSignature? (name : Name) (levels : List Level) (nargs : Nat)
    : M (Option (Array SpineParam)) := do
  if (← read).customCanUnfoldPredicate?.isSome then return none
  let levels ← levels.mapM instantiateLevelMVars
  if levels.any (·.hasMVar) then return none
  let key := { name, levels, nargs, configKey := (← read).configKey : SignatureKey }
  let config ← getConfig
  let signature ← liftM <| realizeValue name key (computeSignature name levels nargs config)
  return signature.params?

private inductive Telescope where
  | value (type : Value)
  | syntax (env : Env) (type : Expr)

private def Telescope.next : Closure → Value → Telescope
  | .mk env body, arg => .syntax (if body.hasLooseBVars then env.push arg else .empty) body

private def Telescope.head (type : Telescope) (needDomain : Bool) : M Value := do
  match type with
  | .syntax env (.forallE name domain body binderInfo) =>
    return .pi name binderInfo (← if needDomain then delay env domain else pure (.sort .zero))
      (.mk env body)
  | .syntax env expr => exposeHead (← eval env expr)
  | .value type => exposeHead type

mutual

private partial def spineDefEq (callbacks : Callbacks) (rigid : Bool) (lhs rhs : Spine) : M Bool := do
  if sameSpine lhs rhs then return true
  match lhs, rhs with
  | .nil, .nil => return true
  | .app lhs arg₁, .app rhs arg₂ =>
    unless ← spineDefEq callbacks rigid lhs rhs do return false
    valueDefEq callbacks rigid arg₁ arg₂
  | .proj lhs typeName₁ idx₁, .proj rhs typeName₂ idx₂ =>
    return typeName₁ == typeName₂ && idx₁ == idx₂ && (← spineDefEq callbacks rigid lhs rhs)
  | _, _ => return false

private partial def spineProbe (lhs rhs : Spine) (ignored : Array Bool := #[]) : M Bool := do
  let some lhsArgs := lhs.toApps? | return false
  let some rhsArgs := rhs.toApps? | return false
  unless lhsArgs.size == rhsArgs.size do return false
  let callbacks : Callbacks := {
    assign := fun _ _ => return false
  }
  for h : i in [:lhsArgs.size] do
    let lhs := lhsArgs[i]
    let rhs := rhsArgs[i]!
    if ignored[i]?.getD false then
      if !(← isEtaAssignableMVar lhs <||> isEtaAssignableMVar rhs) then
        continue
    let outerBudget := (← get).probeBudget
    if outerBudget.isNone then
      modify fun state => { state with probeBudget := some 8 }
    let isEq ← valueDefEq callbacks true lhs rhs
    if outerBudget.isNone then
      modify fun state => { state with probeBudget := none }
    unless isEq do return false
  return true

private partial def typedSpineNoMVarDefEq (callbacks : Callbacks) (rigid : Bool)
    (headType : Value) (lhs rhs : Spine) (ignored : Array Bool := #[]) : M Bool := do
  let some lhsArgs := lhs.toApps? | return ← spineDefEq callbacks rigid lhs rhs
  let some rhsArgs := rhs.toApps? | return ← spineDefEq callbacks rigid lhs rhs
  unless lhsArgs.size == rhsArgs.size do return false
  let mut type := Telescope.value headType
  for h : i in [:lhsArgs.size] do
    let lhs := lhsArgs[i]
    let rhs := rhsArgs[i]!
    match ← type.head (!sameValue lhs rhs && !ignored[i]?.getD false) with
    | .pi _ binderInfo domain body =>
      unless ignored[i]?.getD false || sameValue lhs rhs do
        let isEq ← checkpoint <| if binderInfo.isExplicit then
            valueDefEq callbacks rigid lhs rhs
          else
            withImplicitConfig <| valueDefEq callbacks rigid lhs rhs
        unless isEq do
          unless ← isPropType domain do return false
      type := .next body lhs
    | _ =>
      unless ignored[i]?.getD false do
        unless ← valueDefEq callbacks rigid lhs rhs do return false
  return true

private partial def typedSpineDefEq (callbacks : Callbacks) (rigid : Bool) (headType : Value)
    (lhs rhs : Spine) (ignored : Array Bool := #[]) : M Bool := do
  let some lhsArgs := lhs.toApps? | return ← spineDefEq callbacks rigid lhs rhs
  let some rhsArgs := rhs.toApps? | return ← spineDefEq callbacks rigid lhs rhs
  unless lhsArgs.size == rhsArgs.size do return false
  let schedules := binderSchedules (← quoteSyntax headType)
  let mut type := Telescope.value headType
  let mut args : Array SpineArg := #[]
  for h : i in [:lhsArgs.size] do
    let lhs := lhsArgs[i]
    let rhs := rhsArgs[i]!
    let type' ← type.head (!sameValue lhs rhs)
    match type' with
    | .pi _ binderInfo domain body =>
      unless sameValue lhs rhs do
        args := args.push {
          binderInfo
          isProp := ← isPropType domain
          ignorable := ignored[i]?.getD false
          higherOrderOutParam := ← match schedules[i]? with
            | some schedule => pure schedule.higherOrderOutParam
            | none => isHigherOrderOutParam domain
          dependsOnHigherOrderOutParam := !binderInfo.isInstImplicit &&
            (schedules[i]?.map (·.dependsOnHigherOrderOutParam) |>.getD false)
          lhs
          rhs
        }
      type := .next body lhs
    | _ =>
      unless sameValue lhs rhs do
        args := args.push {
          binderInfo := .default
          isProp := false
          ignorable := ignored[i]?.getD false
          higherOrderOutParam := false
          dependsOnHigherOrderOutParam := false
          lhs
          rhs
        }
  compareSpineArgs callbacks rigid args

private partial def constSpineDefEq (callbacks : Callbacks) (rigid : Bool)
    (name : Name) (levels : List Level) (lhs rhs : Spine) (ignored : Array Bool)
    : M Bool := do
  let closed := (← get).allowProbe
  if let some lhsArgs := lhs.toApps? then
    if let some rhsArgs := rhs.toApps? then
      unless lhsArgs.size == rhsArgs.size do return false
      if let some params ← constSignature? name levels lhsArgs.size then
        if closed then
          for h : i in [:lhsArgs.size] do
            let lhs := lhsArgs[i]
            let rhs := rhsArgs[i]!
            if sameValue lhs rhs || params[i]!.isProp || ignored[i]?.getD false then continue
            let isEq ← if params[i]!.binderInfo.isExplicit then
                valueDefEq callbacks rigid lhs rhs
              else
                withImplicitConfig <| valueDefEq callbacks rigid lhs rhs
            unless isEq do return false
          return true
        let mut args := #[]
        for h : i in [:lhsArgs.size] do
          let lhs := lhsArgs[i]
          let rhs := rhsArgs[i]!
          unless sameValue lhs rhs do
            args := args.push {
              binderInfo := params[i]!.binderInfo
              isProp := params[i]!.isProp
              higherOrderOutParam := params[i]!.higherOrderOutParam
              dependsOnHigherOrderOutParam := params[i]!.dependsOnHigherOrderOutParam
              ignorable := ignored[i]?.getD false
              lhs
              rhs
              : SpineArg }
        return ← compareSpineArgs callbacks rigid args
  if closed then
    if ← spineProbe lhs rhs ignored then return true
    typedSpineNoMVarDefEq callbacks rigid (← constType name levels) lhs rhs ignored
  else
    typedSpineDefEq callbacks rigid (← constType name levels) lhs rhs ignored

private partial def compareSpineArgs (callbacks : Callbacks) (rigid : Bool)
    (args : Array SpineArg) : M Bool := do
  let mut postponed : Array Nat := #[]
  let mut postponedHO : Array Nat := #[]
  let mut refresh := false
  for h : i in [:args.size] do
    let arg := args[i]
    let lhs ← if refresh then refreshMVars arg.lhs else pure arg.lhs
    let rhs ← if refresh then refreshMVars arg.rhs else pure arg.rhs
    if sameValue lhs rhs then continue
    let easy ← isEtaAssignableMVar lhs <||> isEtaAssignableMVar rhs
    let proofEasy ← if arg.isProp then
      isAbstractedAssignableMVar lhs <||> isAbstractedAssignableMVar rhs
    else
      pure false
    if arg.ignorable && !easy && !proofEasy then continue
    if arg.higherOrderOutParam || arg.dependsOnHigherOrderOutParam then
      postponedHO := postponedHO.push i
    else if arg.binderInfo.isExplicit then
      unless arg.isProp && !proofEasy do
        unless ← valueDefEq callbacks rigid lhs rhs do return false
    else if easy then
      unless arg.isProp && !easy do
        unless ← withImplicitConfig <| valueDefEq callbacks rigid lhs rhs do
          return false
    else if !arg.isProp || proofEasy then
      postponed := postponed.push i
    if easy then refresh := true
  for i in postponed do
    let arg := args[i]!
    let lhs ← refreshMVars arg.lhs
    let rhs ← refreshMVars arg.rhs
    if arg.binderInfo.isInstImplicit then
      synthPendingMVar lhs
      synthPendingMVar rhs
    unless ← withImplicitConfig <| valueDefEq callbacks rigid lhs rhs do
      return false
  for i in postponedHO do
    let arg := args[i]!
    let lhs ← refreshMVars arg.lhs
    let rhs ← refreshMVars arg.rhs
    unless ← withImplicitConfig <| valueDefEq callbacks rigid lhs rhs do
      return false
  return true

private partial def tryProofIrrel (callbacks : Callbacks) (lhs rhs : Value) : M Bool := do
  if (← get).probeBudget.isSome then return false
  unless (← getConfig).proofIrrelevance do return false
  match lhs, rhs with
  | .lam name _ lhsDomain lhsBody, .lam _ _ rhsDomain rhsBody =>
    unless ← valueDefEq callbacks true lhsDomain rhsDomain do return false
    let domainExpr ← quote lhsDomain
    withLocalDeclD name domainExpr fun fvar => do
      let var := Value.rigid (.fvar fvar.fvarId!) .nil
      tryProofIrrel callbacks (← applyClosure lhsBody var) (← applyClosure rhsBody var)
  | .lam name _ domain body, _ =>
    let domainExpr ← quote domain
    withLocalDeclD name domainExpr fun fvar => do
      let var := Value.rigid (.fvar fvar.fvarId!) .nil
      tryProofIrrel callbacks (← applyClosure body var) (← apply rhs var)
  | _, .lam name _ domain body =>
    let domainExpr ← quote domain
    withLocalDeclD name domainExpr fun fvar => do
      let var := Value.rigid (.fvar fvar.fvarId!) .nil
      tryProofIrrel callbacks (← apply lhs var) (← applyClosure body var)
  | .rigid .., .rigid ..
  | .rigid .., .unfold ..
  | .unfold .., .rigid ..
  | .unfold .., .unfold .. =>
    let some lhsType ← valueType? lhs | return false
    unless ← isPropType lhsType do return false
    let some rhsType ← valueType? rhs | return false
    unless ← isPropType rhsType do return false
    if (← getOptions).getBool `backward.isDefEq.respectTransparency true then
      valueDefEq callbacks true lhsType rhsType
    else
      withInferConfig <| valueDefEq callbacks true lhsType rhsType
  | _, _ => return false

private partial def tryEtaStruct (callbacks : Callbacks) (lhs rhs : Value) : M Bool := do
  let some lhsType ← valueType? lhs | return false
  let .rigid (.inductive induct _) _ ← exposeHead lhsType | return false
  unless ← useEtaStruct induct do return false
  unless isNonRecStructure (← getEnv) induct do return false
  let numFields := getNonRecStructureNumFields (← getEnv) induct
  unless numFields == 0 || rhs matches .rigid (.ctor ..) _ do return false
  let some rhsType ← valueType? rhs | return false
  unless ← valueDefEq callbacks true lhsType rhsType do return false
  if numFields == 0 then return true
  let .rigid (.ctor ctorName _) spine := rhs | return false
  let some (.ctorInfo info) := (← getEnv).find? ctorName | return false
  unless info.induct == induct do return false
  let some args := spine.toApps? | return false
  unless args.size == info.numParams + info.numFields do return false
  for idx in [:info.numFields] do
    unless ← valueDefEq callbacks true (← project info.induct idx lhs)
        args[info.numParams + idx]! do
      return false
  return true

private partial def conversionFailure (callbacks : Callbacks) (lhs rhs : Value) : M Bool := do
  if (← get).probeBudget.isSome then return false
  if ← synthProjectedMVar lhs <||> synthProjectedMVar rhs then
    return ← valueDefEq callbacks true lhs rhs
  if ← trySingletonProjection callbacks lhs rhs then return true
  if ← trySingletonProjection callbacks rhs lhs then return true
  if ← tryEtaStruct callbacks lhs rhs then return true
  if ← tryEtaStruct callbacks rhs lhs then return true
  onFailure callbacks lhs rhs

private partial def synthProjectedMVar (value : Value) : M Bool := do
  let .mvar id spine := value | return false
  if spine.toApps?.isSome then return false
  unless ← Meta.synthPending id do return false
  modify fun state => { state with convPos := ∅, convNeg := ∅, hasFreeVar := ∅, natLiterals := ∅ }
  return true

private partial def trySingletonProjection (callbacks : Callbacks) (lhs rhs : Value) : M Bool := do
  let some (name, 0, major) := projectionView? lhs | return false
  if isClass (← getEnv) name then return false
  let some ctor := getNonRecStructureCtor? (← getEnv) name | return false
  unless ctor.numFields == 1 do return false
  let major ← exposeHead major (demand := true)
  let .mvar id spine := major | return false
  unless spine.toApps?.isSome do return false
  if ← id.isReadOnlyOrSyntheticOpaque then return false
  let some type ← valueType? major | return false
  let .rigid (.inductive typeName levels) params ← exposeHead type | return false
  unless typeName == name do return false
  let value ← apply (← applySpine (← evalConst ctor.name levels) params) rhs
  checkpoint <| assignment callbacks major value

private partial def valueHasExprMVar (value : Value) : M Bool := do
  if let some result := unsafe (← get).hasExprMVar.get? { value } then return result
  let result ← match value with
    | .mvar .. => pure true
    | .rigid _ spine | .unfold _ _ spine => spineHasExprMVar spine
    | .lam _ _ domain (.mk env body) | .pi _ _ domain (.mk env body) =>
      pure body.hasExprMVar <||> valueHasExprMVar domain <||> envHasExprMVar env
    | .thunk _ env expr => pure expr.hasExprMVar <||> envHasExprMVar env
    | .app fn arg => valueHasExprMVar fn <||> valueHasExprMVar arg
    | .proj _ _ value => valueHasExprMVar value
    | .letE _ _ type value (.mk env body) =>
      pure body.hasExprMVar <||> valueHasExprMVar type <||>
        valueHasExprMVar value <||> envHasExprMVar env
    | .sort _ | .lit _ => pure false
  modify fun state => { state with hasExprMVar := unsafe cacheInsert state.hasExprMVar { value } result }
  return result

private partial def spineHasExprMVar : Spine → M Bool
  | .nil => return false
  | .app prev arg => spineHasExprMVar prev <||> valueHasExprMVar arg
  | .proj prev _ _ => spineHasExprMVar prev

private partial def envHasExprMVar : Env → M Bool
  | .mk values => do
    for i in [:values.size] do
      if ← valueHasExprMVar (values.get! i) then return true
    return false

private partial def valueDefEq (callbacks : Callbacks) (rigid : Bool) (lhs rhs : Value) : M Bool := do
  if sameValue lhs rhs then return true
  let forcedLhs ← force lhs
  let forcedRhs ← force rhs
  if sameValue forcedLhs forcedRhs then return true
  let closed := (← get).allowProbe || (!(← valueHasExprMVar lhs) && !(← valueHasExprMVar rhs))
  let useCache := closed && (← get).probeBudget.isNone
  unless useCache do
    return ← valueDefEqNoCache callbacks rigid lhs rhs
  let configKey := (← read).configKey
  let key := if (unsafe decide (ptrAddrUnsafe forcedLhs < ptrAddrUnsafe forcedRhs)) then
      { lhs := forcedLhs, rhs := forcedRhs, configKey : ConversionKey }
    else
      { lhs := forcedRhs, rhs := forcedLhs, configKey : ConversionKey }
  if unsafe (← get).convPos.contains key then return true
  if rigid && unsafe (← get).convNeg.contains key then
    return false
  let result ← valueDefEqNoCache callbacks rigid lhs rhs
  if result then
    modify fun state => { state with convPos := unsafe cacheInsert state.convPos key () }
  else if rigid && !(forcedLhs matches .lam ..) && !(forcedRhs matches .lam ..) then
    modify fun state => { state with convNeg := unsafe cacheInsert state.convNeg key () }
  return result

private partial def valueDefEqNoCache (callbacks : Callbacks) (rigid : Bool)
    (lhs rhs : Value) : M Bool := do
  if let some budget := (← get).probeBudget then
    if budget == 0 then return false
    modify fun state => { state with probeBudget := some (budget - 1) }
  let lhsSyntax := lhs
  let rhsSyntax := rhs
  let lhs ← force lhs
  let rhs ← force rhs
  trace[Meta.isDefEq.closure] "[{toString (← getTransparency)}] {← quote lhs} =?= {← quote rhs}"
  let compareExposed (lhs' rhs' : Value) : M Bool := do
    let hinted? ← catchInternalId isDefEqStuckExceptionId
      (some <$> checkpoint (valueDefEq callbacks true lhs' rhs')) (fun _ => return none)
    match hinted? with
    | some true => return true
    | none =>
      if ← conversionFailure callbacks lhs rhs then return true
      Meta.throwIsDefEqStuck
    | some false => pure ()
    conversionFailure callbacks lhs rhs
  if sameValue lhs rhs then return true
  if let some (typeName₁, idx₁, lhs) := projectionView? lhs then
    if let some (typeName₂, idx₂, rhs) := projectionView? rhs then
      if typeName₁ == typeName₂ && idx₁ == idx₂ then
        let isEq ← checkpoint <| if isClass (← getEnv) typeName₁ then
          withImplicitConfig <| valueDefEq callbacks true lhs rhs
        else
          valueDefEq callbacks true lhs rhs
        if isEq then return true
  match lhs, rhs with
  | .lam name _ domain body, other =>
    unless other matches .lam .. do
      if let some other ← reduceMVar other then
        return ← valueDefEq callbacks rigid lhs other
      if !rigid then return false
      if let .mvar _ spine := other then
        if spine.toApps?.isSome then
          if ← checkpoint <| assignment callbacks rhsSyntax lhsSyntax then
            return true
      let domainExpr ← quote domain
      if ← checkpoint <| withLocalDeclD name domainExpr fun fvar => do
          let var := Value.rigid (.fvar fvar.fvarId!) .nil
          valueDefEq callbacks true (← applyClosure body var) (← apply other var) then
        return true
      return ← conversionFailure callbacks lhs rhs
  | other, .lam name _ domain body =>
    unless other matches .lam .. do
      if let some other ← reduceMVar other then
        return ← valueDefEq callbacks rigid other rhs
      if !rigid then return false
      if let .mvar _ spine := other then
        if spine.toApps?.isSome then
          if ← checkpoint <| assignment callbacks lhsSyntax rhsSyntax then
            return true
      let domainExpr ← quote domain
      if ← checkpoint <| withLocalDeclD name domainExpr fun fvar => do
          let var := Value.rigid (.fvar fvar.fvarId!) .nil
          valueDefEq callbacks true (← apply other var) (← applyClosure body var) then
        return true
      return ← conversionFailure callbacks lhs rhs
  | _, _ => pure ()
  match lhs, rhs with
  | .lit a, .lit b => if a == b then return true
  | _, _ => pure ()
  match natView lhs, natView rhs with
  | some none, some none => return true
  | some (some lhs), some (some rhs) => return ← valueDefEq callbacks rigid lhs rhs
  | some _, some _ => return false
  | _, _ => pure ()
  match lhs, rhs with
  | .sort u, .sort v => isLevelDefEqAux u v
  | .lit a, .lit b => return a == b
  | lhs@(.mvar _ spine), .lit (.strVal _) =>
    match ← reduceMVar lhs with
    | some lhs => valueDefEq callbacks rigid lhs rhs
    | none =>
      if !rigid then return false
      if spine.toApps?.isSome then
        assignment callbacks lhsSyntax rhsSyntax
      else
        conversionFailure callbacks lhs rhs
  | .lit (.strVal _), rhs@(.mvar _ spine) =>
    match ← reduceMVar rhs with
    | some rhs => valueDefEq callbacks rigid lhs rhs
    | none =>
      if !rigid then return false
      if spine.toApps?.isSome then
        assignment callbacks rhsSyntax lhsSyntax
      else
        conversionFailure callbacks lhs rhs
  | .lit (.strVal value), rhs =>
    let rhs' ← exposeHead rhs (demand := true)
    if sameValue rhs rhs' then
      compareExposed (← expandStringLit value) rhs
    else
      compareExposed (.lit (.strVal value)) rhs'
  | lhs, .lit (.strVal value) =>
    let lhs' ← exposeHead lhs (demand := true)
    if sameValue lhs lhs' then
      compareExposed lhs (← expandStringLit value)
    else
      compareExposed lhs' (.lit (.strVal value))
  | .rigid head₁ spine₁, .rigid head₂ spine₂ =>
    let headsMatch := rigidHeadMatches head₁ head₂
    if headsMatch then
      let ignored ← headAbsentArgs head₁
      let spineEq := do
        let allowProbe := (← get).allowProbe
        if let .const name levels := quoteHead head₁ then
          return ← constSpineDefEq callbacks rigid name levels spine₁ spine₂ ignored
        match ← headType? head₁ with
        | some type =>
          if allowProbe then
            typedSpineNoMVarDefEq callbacks rigid type spine₁ spine₂ ignored
          else
            typedSpineDefEq callbacks rigid type spine₁ spine₂ ignored
        | none => spineDefEq callbacks rigid spine₁ spine₂
      let isEq ← match head₁, head₂ with
        | .axiom _ _, .axiom _ _
        | .ctor _ _, .ctor _ _
        | .recursor _ _, .recursor _ _
        | .quot _ _, .quot _ _
        | .inductive _ _, .inductive _ _ =>
          spineThenLevels spineEq (rigidHeadLevelsDefEq head₁ head₂)
        | _, _ => checkpoint spineEq
      if isEq then return true
    if !rigid then return false
    if ← tryProofIrrel callbacks lhs rhs then return true
    if head₁ matches .ctor .. then
      if head₂ matches .ctor .. then return false
    let lhs' ← exposeHead lhs (demand := true)
    let rhs' ← exposeHead rhs (demand := true)
    if !sameValue lhs lhs' || !sameValue rhs rhs' then
      compareExposed lhs' rhs'
    else
      conversionFailure callbacks lhs rhs
  | .mvar id₁ spine₁, .mvar id₂ spine₂ =>
    match ← reduceMVar lhs with
    | some lhs => return ← valueDefEq callbacks rigid lhs rhs
    | none => pure ()
    match ← reduceMVar rhs with
    | some rhs => return ← valueDefEq callbacks rigid lhs rhs
    | none => pure ()
    if id₁ == id₂ then
      let type ← eval .empty (← id₁.getDecl).type
      if ← typedSpineDefEq callbacks false type spine₁ spine₂ then return true
    match spine₁, spine₂ with
    | .proj prev₁ typeName₁ idx₁, .proj prev₂ typeName₂ idx₂ =>
      if typeName₁ == typeName₂ && idx₁ == idx₂ then
        return ← valueDefEq callbacks true (.mvar id₁ prev₁) (.mvar id₂ prev₂)
    | _, _ => pure ()
    if !rigid then return false
    if spine₁.toApps?.isSome then
      assignment callbacks lhsSyntax rhsSyntax
    else if spine₂.toApps?.isSome then
      assignment callbacks rhsSyntax lhsSyntax
    else
      conversionFailure callbacks lhs rhs
  | .mvar _ spine, _ =>
    match ← reduceMVar lhs with
    | some lhs => return ← valueDefEq callbacks rigid lhs rhs
    | none => pure ()
    if let some (lhsFn, lhsArg) := applicationView? lhs then
      if let some (rhsFn, rhsArg) := applicationView? rhs then
        if spine.toApps?.isNone then
          if ← checkpoint do
              unless ← valueDefEq callbacks true lhsFn rhsFn do return false
              valueDefEq callbacks true lhsArg rhsArg then
            return true
    if !rigid then return false
    if spine.toApps?.isSome then
      if ← checkpoint <| assignment callbacks lhsSyntax rhsSyntax then
        return true
      let rhs' ← exposeHead rhs (demand := true)
      if sameValue rhs rhs' then conversionFailure callbacks lhs rhs
      else compareExposed lhs rhs'
    else
      let rhs' ← exposeHead rhs (demand := true)
      if sameValue rhs rhs' then conversionFailure callbacks lhs rhs
      else compareExposed lhs rhs'
  | _, .mvar _ spine =>
    match ← reduceMVar rhs with
    | some rhs => return ← valueDefEq callbacks rigid lhs rhs
    | none => pure ()
    if let some (lhsFn, lhsArg) := applicationView? lhs then
      if let some (rhsFn, rhsArg) := applicationView? rhs then
        if spine.toApps?.isNone then
          if ← checkpoint do
              unless ← valueDefEq callbacks true lhsFn rhsFn do return false
              valueDefEq callbacks true lhsArg rhsArg then
            return true
    if !rigid then return false
    if spine.toApps?.isSome then
      if ← checkpoint <| assignment callbacks rhsSyntax lhsSyntax then
        return true
      let lhs' ← exposeHead lhs (demand := true)
      if sameValue lhs lhs' then conversionFailure callbacks lhs rhs
      else compareExposed lhs' rhs
    else
      let lhs' ← exposeHead lhs (demand := true)
      if sameValue lhs lhs' then conversionFailure callbacks lhs rhs
      else compareExposed lhs' rhs
  | .unfold name₁ levels₁ spine₁, .unfold name₂ levels₂ spine₂ =>
    let headsMatch := name₁ == name₂ && levels₁.length == levels₂.length
    if headsMatch then
      let ignored ← absentArgs name₁
      let spineEq := constSpineDefEq callbacks rigid name₁ levels₁ spine₁ spine₂ ignored
      if ← spineThenLevels spineEq
          (levelListDefEq levels₁ levels₂) then
        return true
    if !rigid then return false
    if !headsMatch && spine₁.length > 0 && spine₁.length == spine₂.length &&
        isMatcherCore (← getEnv) name₁ && isMatcherCore (← getEnv) name₂ then
      if ← checkpoint do
          unless ← valueDefEq callbacks true (← evalConst name₁ levels₁)
              (← evalConst name₂ levels₂) do return false
          typedSpineDefEq callbacks true (← constType name₁ levels₁) spine₁ spine₂ then
        return true
    if ← tryProofIrrel callbacks lhs rhs then return true
    let lhsProj? ← getProjectionFnInfo? name₁
    let rhsProj? ← getProjectionFnInfo? name₂
    if lhsProj?.isSome && rhsProj?.isNone then
      if let some rhs' ← unfoldValueDemand rhs then
        return ← compareExposed lhs rhs'
    else if lhsProj?.isNone && rhsProj?.isSome then
      if let some lhs' ← unfoldValueDemand lhs then
        return ← compareExposed lhs' rhs
    if let some lhs' ← reduceProjectionApp name₁ spine₁ then
      if !sameValue lhs lhs' then return ← compareExposed lhs' rhs
    if let some rhs' ← reduceProjectionApp name₂ spine₂ then
      if !sameValue rhs rhs' then return ← compareExposed lhs rhs'
    if let some lhs' ← reduceNatExtension lhs then
      return ← compareExposed lhs' rhs
    if let some rhs' ← reduceNatExtension rhs then
      return ← compareExposed lhs rhs'
    let lhsHint := (← getConstInfo name₁).hints
    let rhsHint := (← getConstInfo name₂).hints
    if lhsHint.lt rhsHint then
      if let some lhs' ← unfoldValueDemand lhs then
        return ← compareExposed lhs' rhs
    else if rhsHint.lt lhsHint then
      if let some rhs' ← unfoldValueDemand rhs then
        return ← compareExposed lhs rhs'
    let lhs' := (← unfoldValueDemand lhs).getD lhs
    let rhs' := (← unfoldValueDemand rhs).getD rhs
    if !sameValue lhs lhs' || !sameValue rhs rhs' then
      compareExposed lhs' rhs'
    else
      conversionFailure callbacks lhs rhs
  | .unfold .., _ =>
    if !rigid then return false
    if ← tryProofIrrel callbacks lhs rhs then return true
    if let some rhs' ← reduceIota rhs (demand := true) then
      return ← compareExposed lhs rhs'
    if let some lhs ← reduceNatExtension lhs then
      return ← compareExposed lhs rhs
    match ← unfoldValueDemand lhs with
    | some lhs => compareExposed lhs rhs
    | none => conversionFailure callbacks lhs rhs
  | _, .unfold .. =>
    if !rigid then return false
    if ← tryProofIrrel callbacks lhs rhs then return true
    if let some lhs' ← reduceIota lhs (demand := true) then
      return ← compareExposed lhs' rhs
    if let some rhs ← reduceNatExtension rhs then
      return ← compareExposed lhs rhs
    match ← unfoldValueDemand rhs with
    | some rhs => compareExposed lhs rhs
    | none => conversionFailure callbacks lhs rhs
  | .pi name _ domain₁ body₁, .pi _ _ domain₂ body₂
  | .lam name _ domain₁ body₁, .lam _ _ domain₂ body₂ =>
    if !(← valueDefEq callbacks rigid domain₁ domain₂) then return false
    let domain ← quote domain₁
    withLocalDeclD name domain fun fvar =>
      let var := Value.rigid (.fvar fvar.fvarId!) .nil
      do valueDefEq callbacks rigid (← applyClosure body₁ var) (← applyClosure body₂ var)
  | .lam name _ domain body, other =>
    if !rigid then return false
    let domainExpr ← quote domain
    withLocalDeclD name domainExpr fun fvar =>
      let var := Value.rigid (.fvar fvar.fvarId!) .nil
      do valueDefEq callbacks true (← applyClosure body var) (← apply other var)
  | other, .lam name _ domain body =>
    if !rigid then return false
    let domainExpr ← quote domain
    withLocalDeclD name domainExpr fun fvar =>
      let var := Value.rigid (.fvar fvar.fvarId!) .nil
      do valueDefEq callbacks true (← apply other var) (← applyClosure body var)
  | .app fn₁ arg₁, .app fn₂ arg₂ =>
    unless ← valueDefEq callbacks rigid fn₁ fn₂ do return false
    valueDefEq callbacks rigid arg₁ arg₂
  | .proj typeName₁ idx₁ value₁, .proj typeName₂ idx₂ value₂ =>
    return typeName₁ == typeName₂ && idx₁ == idx₂ && (← valueDefEq callbacks rigid value₁ value₂)
  | .letE _ nondep₁ type₁ value₁ body₁, .letE name nondep₂ type₂ value₂ body₂ =>
    if nondep₁ != nondep₂ || !(← valueDefEq callbacks rigid type₁ type₂) ||
        !(← valueDefEq callbacks rigid value₁ value₂) then return false
    let type ← quote type₁
    let value ← quote value₁
    withLetDecl name type value (nondep := nondep₁) fun fvar =>
      let var := Value.rigid (.fvar fvar.fvarId!) .nil
      do valueDefEq callbacks rigid (← applyClosure body₁ var) (← applyClosure body₂ var)
  | _, _ =>
    if !rigid then return false
    if ← tryProofIrrel callbacks lhs rhs then return true
    let lhs' ← exposeHead lhs (demand := true)
    let rhs' ← exposeHead rhs (demand := true)
    if !sameValue lhs lhs' || !sameValue rhs rhs' then
      valueDefEq callbacks true lhs' rhs'
    else
      conversionFailure callbacks lhs rhs

end

/-- Compare expressions by evaluating them to closure-based semantic values. -/
def isDefEqCore (callbacks : Callbacks) (lhs rhs : Expr) : MetaM Bool := do
  StateRefT'.run' (s := { allowProbe := !lhs.hasExprMVar && !rhs.hasExprMVar }) do
    valueDefEq callbacks true (← eval .empty lhs) (← eval .empty rhs)

builtin_initialize registerTraceClass `Meta.isDefEq.closure

end Lean.Meta.ClosureDefEq
