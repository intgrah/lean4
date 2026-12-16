/*
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura

Quotient types.
*/
#pragma once
#include "kernel/environment.h"

namespace lean {
class quot_consts {
    static name * g_quot;
    static name * g_quot_lift;
    static name * g_quot_ind;
    static name * g_quot_mk;

    static bool is_prop_lift(expr const & fn) {
        levels const & ls = const_levels(fn);
        return const_name(fn) == *g_quot_lift && length(ls) == 2 && normalizes_to_zero(head(ls));
    }

    friend bool quot_is_decl(name const & n);
    friend bool quot_is_rec(name const & n);
    template<typename WHNF> friend optional<expr> quot_reduce_rec(expr const & e, WHNF const & whnf);
    template<typename WHNF, typename IS_STUCK> friend optional<expr> quot_is_stuck(expr const & e, WHNF const & whnf, IS_STUCK const & is_stuck);
    friend class environment;
    friend void initialize_quot();
    friend void finalize_quot();
};

inline bool quot_is_decl(name const & n) {
    return n == *quot_consts::g_quot || n == *quot_consts::g_quot_lift || n == *quot_consts::g_quot_ind || n == *quot_consts::g_quot_mk;
}

inline bool quot_is_rec(name const & n) {
    return n == *quot_consts::g_quot_lift || n == *quot_consts::g_quot_ind;
}

/** \brief Try to reduce a `quot` recursor application (i.e., `quot.lift` or `quot.ind` application).

    `whnf : expr -> expr` */
template<typename WHNF> optional<expr> quot_reduce_rec(expr const & e, WHNF const & whnf) {
    expr const & fn = get_app_fn(e);
    if (!is_constant(fn))
        return none_expr();
    unsigned mk_pos;
    if (const_name(fn) == *quot_consts::g_quot_lift) {
        mk_pos = 5;
    } else if (const_name(fn) == *quot_consts::g_quot_ind) {
        mk_pos = 4;
    } else {
        return none_expr();
    }
    buffer<expr> args;
    get_app_args(e, args);
    if (args.size() <= mk_pos)
        return none_expr();

    auto apply = [&](expr const & a) {
        expr r = mk_app(args[3], a);
        size_t arity = mk_pos + 1;
        if (args.size() > arity)
            r = mk_app(r, args.size() - arity, args.begin() + arity);
        return some_expr(r);
    };
    bool prop_lift = quot_consts::is_prop_lift(fn);
    expr major = prop_lift ? args[mk_pos] : whnf(args[mk_pos]);
    if (is_constant(get_app_fn(major), *quot_consts::g_quot_mk) && get_app_num_args(major) == 3)
        return apply(app_arg(major));
    if (!prop_lift)
        return none_expr();

    expr const & p = args[0];
    expr const & rel = args[1];
    expr quot = mk_app(mk_constant(*quot_consts::g_quot, {mk_level_zero()}), p, rel);
    expr motive = mk_lambda(name(), quot, lift_loose_bvars(p, 1));
    expr id = mk_lambda(name(), p, mk_bvar(0));
    return apply(mk_app({mk_constant(*quot_consts::g_quot_ind, {mk_level_zero()}), p, rel, motive, id, major}));
}

/** \brief Return a non-none expression that is preventing the `quot` recursor application from being reduced.

    `whnf : expr -> expr`
    `is_stuck : expr -> optional<expr> */
template<typename WHNF, typename IS_STUCK> optional<expr> quot_is_stuck(expr const & e, WHNF const & whnf, IS_STUCK const & is_stuck) {
    expr const & fn = get_app_fn(e);
    if (!is_constant(fn) || quot_consts::is_prop_lift(fn))
        return none_expr();
    unsigned mk_pos;
    if (const_name(fn) == *quot_consts::g_quot_lift) {
        mk_pos = 5;
    } else if (const_name(fn) == *quot_consts::g_quot_ind) {
        mk_pos = 4;
    } else {
        return none_expr();
    }

    buffer<expr> args;
    get_app_args(e, args);
    if (args.size() <= mk_pos)
        return none_expr();

    return is_stuck(whnf(args[mk_pos]));
}

void initialize_quot();
void finalize_quot();
}
