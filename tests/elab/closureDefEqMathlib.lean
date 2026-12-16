module

import Lean

/-!
Regression tests reduced from mathlib failures with closure-based conversion.
-/

def matchesAuxPattern (pfx s : String) : Bool :=
  s.startsWith pfx && (s.drop pfx.length).all (·.isDigit) && s.rawEndPos > pfx.rawEndPos

def allDigits (s : String) : Bool := s.all (·.isDigit)

def allDigitsExplicit (s : String) : Bool := s.all (fun c : Char => c.isDigit)
