"""What tools/from_twee.py is asked, the most general theory first. Capital letters are variables.

`on` names the theories below. `use` and `use_for` (for one theorem) are the only rules that the prover is told: a short list gives short
proofs, and one that has to be long shows that a notion is missing below."""
CASES = {
    'logic/boolean': dict(constant='all', about='''Boolean algebra from three axioms (Huntington, 1933), and "all" as what holds always.

or(X, Y), not(X), and(X, Y) are as in logic. differ(X, Y): one of the two holds, and not both. With differ as the sum and "and" as the
product it is a ring, and that is the notion which makes the diagonal argument short.''', axioms='''
        or_turn     : or(X, Y) = or(Y, X)
        or_assoc    : or(or(X, Y), Z) = or(X, or(Y, Z))
        huntington  : or(not(or(not(X), Y)), not(or(not(X), not(Y)))) = X
        excluded    : or(X, not(X)) = all''', defs='''
        and      : and(X, Y) = not(or(not(X), not(Y)))
        differ   : differ(X, Y) = or(and(X, not(Y)), and(not(X), Y))''', goals='''
        not_not     : not(not(X)) = X
        and_turn    : and(X, Y) = and(Y, X)
        and_assoc   : and(and(X, Y), Z) = and(X, and(Y, Z))
        or_same     : or(X, X) = X
        and_same    : and(X, X) = X
        or_all      : or(X, all) = all
        and_all     : and(X, all) = X
        or_and      : or(X, and(X, Y)) = X
        and_or      : and(X, or(X, Y)) = X
        over_or     : and(X, or(Y, Z)) = or(and(X, Y), and(X, Z))
        not_or      : not(or(X, Y)) = and(not(X), not(Y))
        not_and     : not(and(X, Y)) = or(not(X), not(Y))
        and_not     : and(X, not(X)) = not(all)
        and_never   : and(X, not(all)) = not(all)
        or_never    : or(X, not(all)) = X
        and_within  : and(and(X, Y), not(X)) = not(all)
        and_but     : and(and(X, Y), not(and(X, Z))) = and(X, and(Y, not(Z)))
        over_differ : and(X, differ(Y, Z)) = differ(and(X, Y), and(X, Z))
        differ_not  : differ(X, not(X)) = all
        over_and    : or(X, and(Y, Z)) = and(or(X, Y), or(X, Z))
        or_none     : or(X, not(all)) = X''', use_for={
        'not_and': 'not_or not_not and_def', 'and_not': 'and_def excluded not_not or_turn', 'and_never': 'and_def or_all not_not or_turn', 'or_never': 'or_and and_never or_turn',
        'and_within': 'and_assoc and_turn and_not and_never', 'and_but': 'not_and over_or and_within or_never or_turn and_assoc', 'over_differ': 'differ_def over_or and_but and_turn', 'or_none': 'or_never'}),
    'relations/basics': dict(constant='all', on=['logic/boolean'], about='''Relations, with Tarski's axioms (1941). A wire is a relation, not a program.

  or(R, S), not(R)   as in logic           then(R, S)  x R y and y S z for some y
  same               x and y are the same  turn(R)     x R y, read from y to x''', axioms='''
        then_assoc  : then(then(X, Y), Z) = then(X, then(Y, Z))
        then_or     : then(or(X, Y), Z) = or(then(X, Z), then(Y, Z))
        then_same   : then(X, same) = X
        turn_turn   : turn(turn(X)) = X
        turn_or     : turn(or(X, Y)) = or(turn(X), turn(Y))
        turn_then   : turn(then(X, Y)) = then(turn(Y), turn(X))
        then_left   : or(then(turn(X), not(then(X, Y))), not(Y)) = not(Y)''', goals='''
        same_then   : then(same, X) = X
        then_or_right : then(X, or(Y, Z)) = or(then(X, Y), then(X, Z))
        turn_same   : turn(same) = same
        turn_not    : turn(not(X)) = not(turn(X))
        turn_all    : turn(all) = all
        turn_and    : turn(and(X, Y)) = and(turn(X), turn(Y))
        then_not_all : then(not(then(X, all)), all) = not(then(X, all))
        then_part   : or(then(X, and(Y, Z)), then(X, Y)) = then(X, Y)
        on_itself   : and(same, then(and(X, same), all)) = and(same, X)'''),
    'relations/diagonal': dict(constant='same', on=['relations/basics'], use='''or_turn or_all and_turn and_all over_differ differ_not then_same
        then_part on_itself differ_def''',
        about='''The diagonal argument, for every relation R: no column of R is the set of all x that R does not relate to themselves.

outside(R) holds for x and any y if x R x does not.''', defs='''
        outside  : outside(X) = then(and(not(X), same), all)''', goals='''
        diagonal : then(all, differ(X, outside(X))) = all'''),
    'relations/inside': dict(constant='all', on=['relations/basics'], about='''"All that is related to x is related to y", for every relation (the residual of relation algebra).

inside(R, S)   x and y with: whatever R relates to x, S relates to y      alike(R)   the same things are related to x and to y
The two theorems inside_use and inside_make are an adjunction: then(R, S) is part of T exactly when S is part of inside(R, T).
With "is a member of" for R, inside is "is a subset of" and alike is "has the same members".
"R is part of S" is written or(R, S) = S.''', defs='''
        inside   : inside(X, Y) = not(then(turn(X), not(Y)))
        alike    : alike(X) = and(inside(X, X), turn(inside(X, X)))''', goals='''
        less_then    : or(then(X, Y), then(or(X, Z), Y)) = then(or(X, Z), Y)
        more_then    : or(then(X, Y), then(X, or(Y, Z))) = then(X, or(Y, Z))
        all_all      : then(all, all) = all
        all_none    : then(all, not(all)) = not(all)
        then_none   : then(X, not(all)) = not(all)
        none_then   : then(not(all), X) = not(all)
        inside_use   : or(then(X, inside(X, Y)), Y) = Y
        inside_make  : or(Y, inside(X, then(X, Y))) = inside(X, then(X, Y))
        inside_grow  : or(inside(X, Y), inside(X, or(Y, Z))) = inside(X, or(Y, Z))
        inside_less  : or(inside(X, Y), inside(and(X, Z), Y)) = inside(and(X, Z), Y)
        inside_self  : or(same, inside(X, X)) = inside(X, X)
        inside_two   : or(then(X, then(inside(X, Y), inside(Y, Z))), Z) = Z
        inside_twice : or(then(inside(X, Y), inside(Y, Z)), inside(X, Z)) = inside(X, Z)
        inside_none  : or(turn(not(then(all, X))), inside(X, Y)) = inside(X, Y)
        alike_self   : or(same, alike(X)) = alike(X)
        alike_turn   : turn(alike(X)) = alike(X)
        alike_inside : or(alike(X), inside(X, X)) = inside(X, X)
        alike_two    : or(then(alike(X), alike(X)), inside(X, X)) = inside(X, X)
        alike_two_turned : or(then(alike(X), alike(X)), turn(inside(X, X))) = turn(inside(X, X))
        alike_twice  : or(then(alike(X), alike(X)), alike(X)) = alike(X)
        any_use     : or(inside(or(same, X), Y), Y) = Y
        any_into    : or(X, inside(Y, or(then(Y, X), Y))) = inside(Y, or(then(Y, X), Y))
        any_in      : and(X, inside(Y, or(then(Y, X), Y))) = X
        any_carried : or(then(X, alike(X)), X) = X''', use_for={
        'any_use': 'less_then same_then inside_use or_turn or_assoc',
        'any_into': 'inside_make inside_grow or_turn or_assoc',
        'any_in': 'any_into and_or or_turn',
        'any_carried': 'more_then alike_inside inside_use or_assoc or_turn',
        'less_then': 'then_or or_assoc or_same or_turn',
        'more_then': 'then_or_right or_assoc or_same or_turn',
        'all_all': 'less_then same_then or_all or_turn',
        'all_none': 'then_left turn_all all_all or_none',
        'then_none': 'less_then all_none or_all or_none or_turn',
        'none_then': 'then_none turn_then turn_not turn_all turn_turn',
        'inside_less': 'or_turn or_assoc and_turn inside_def not_or not_and not_not then_or and_or or_and turn_and turn_or',
        'inside_two': 'or_turn or_assoc or_same then_assoc then_or then_or_right inside_use',
        'inside_twice': 'or_turn or_assoc or_same inside_make inside_grow inside_two',
        'alike_two': 'or_turn or_assoc or_same then_or then_or_right alike_inside inside_twice',
        'inside_grow': 'or_turn and_turn inside_def not_or not_and not_not then_part and_or',
        'alike_two_turned': 'turn_turn turn_or turn_then alike_turn alike_two',
        'alike_twice': 'over_and alike_two alike_two_turned alike_def'}),
    'relations/single': dict(constant='all', on=['relations/inside'], about='''Relations that give one value at most, made from any relation.

only(R)       x R y, and x R nothing else
other(R, S)   what R gives, and where R gives nothing, what S gives
"R gives one value at most" is written or(then(turn(R), R), same) = same: what comes from the same x is the same.''', defs='''
        only     : only(X) = and(X, not(then(X, not(same))))
        other    : other(X, Y) = or(X, and(Y, not(then(X, all))))''', goals='''
        only_part : or(only(X), X) = X
        only_apart : or(only(X), inside(turn(only(X)), same)) = inside(turn(only(X)), same)
        only_one  : or(then(turn(only(X)), only(X)), same) = same
        only_match : or(then(turn(X), only(X)), same) = same
        gap       : then(turn(X), and(Y, not(then(X, all)))) = not(all)
        gap_turn  : then(turn(and(Y, not(then(X, all)))), X) = not(all)
        both_less : or(then(turn(X), X), then(turn(or(X, Y)), or(X, Y))) = then(turn(or(X, Y)), or(X, Y))
        only_less : or(then(turn(and(only(X), Y)), and(only(X), Y)), same) = same
        other_one : or(then(turn(other(only(X), only(Y))), other(only(X), only(Y))), same) = same''', use_for={
        'gap': 'or_turn or_none and_turn then_left then_part not_not',
        'gap_turn': 'gap turn_turn turn_then turn_not turn_all',
        'only_less': 'or_turn or_assoc or_and both_less only_one',
        'both_less': 'or_turn or_assoc or_same turn_or then_or then_or_right',
        'only_apart': 'or_turn or_assoc or_and and_turn turn_and turn_turn turn_not inside_less inside_def only_def',
        'other_one': 'or_turn or_assoc or_none or_same turn_or then_or then_or_right gap gap_turn only_one only_less other_def',
        'only_one': 'or_turn or_assoc or_same then_or then_or_right inside_use only_apart'}),
    'relations/solutions': dict(constant='all', on=['relations/single'], about='''Solving an equation, for all relations: where do A and B give the same?

solutions(A, B)   x and any y: there is a z with x A z and x B z      through(E)   y and any z: E gives y, from some x
only(X) is any relation that gives one value at most, from relations/single: a map that may have gaps.
Read x as a substitution and x A z as "x makes z out of the term A". Then x E y is "y is x after e", for a fixed substitution e:
then(E, A) is the term A with e filled in, and through(E) are the substitutions that go through e.
round is one round of unification: the solutions of A = B that go through e are the solutions of e(A) = e(B), followed by e.''', defs='''
        solutions : solutions(X, Y) = then(and(X, Y), all)
        through   : through(X) = then(turn(X), all)''', goals='''
        halves      : or(and(X, Y), and(X, not(Y))) = X
        miss        : or(then(X, not(then(turn(X), Z))), not(Z)) = not(Z)
        miss_less   : or(then(X, and(Y, not(then(turn(X), Z)))), not(Z)) = not(Z)
        miss_none   : and(then(X, and(Y, not(then(turn(X), Z)))), Z) = not(all)
        cut         : or(then(X, and(Y, then(turn(X), Z))), then(X, and(Y, not(then(turn(X), Z))))) = then(X, Y)
        cut_and     : and(then(X, Y), Z) = and(then(X, and(Y, then(turn(X), Z))), Z)
        modular     : or(and(then(X, Y), Z), then(X, and(Y, then(turn(X), Z)))) = then(X, and(Y, then(turn(X), Z)))
        back_part   : or(then(turn(only(X)), then(only(X), Y)), Y) = Y
        over_less   : or(then(X, and(Y, Z)), and(then(X, Y), then(X, Z))) = and(then(X, Y), then(X, Z))
        over_more   : or(and(then(only(X), Y), then(only(X), Z)), then(only(X), and(Y, Z))) = then(only(X), and(Y, Z))
        over_only   : then(only(X), and(Y, Z)) = and(then(only(X), Y), then(only(X), Z))
        back_more   : or(and(then(turn(X), all), Y), then(turn(X), then(X, Y))) = then(turn(X), then(X, Y))
        back_less   : or(then(turn(only(X)), then(only(X), Y)), and(then(turn(only(X)), all), Y)) = and(then(turn(only(X)), all), Y)
        projection  : then(turn(only(X)), then(only(X), Y)) = and(through(only(X)), Y)
        filled      : solutions(then(only(X), Y), then(only(X), Z)) = then(only(X), solutions(Y, Z))
        round       : then(turn(only(X)), solutions(then(only(X), Y), then(only(X), Z))) = and(through(only(X)), solutions(Y, Z))
        through_two : through(then(X, Y)) = then(turn(Y), through(X))''', use_for={
        'halves': 'over_or excluded and_all',
        'miss': 'then_left turn_turn',
        'miss_less': 'or_turn or_assoc and_turn then_part miss',
        'miss_none': 'miss_less not_or not_not not_and and_assoc and_turn excluded and_same or_turn or_all and_all or_none',
        'cut': 'then_or_right halves',
        'cut_and': 'cut miss_none over_or and_turn or_none',
        'modular': 'cut_and or_and or_turn and_turn',
        'back_part': 'only_one then_or same_then then_assoc',
        'over_less': 'over_and then_part and_turn or_turn',
        'over_more': 'modular back_part or_turn or_assoc and_turn or_and then_or_right and_or over_or then_assoc',
        'over_only': 'over_less over_more or_turn',
        'back_more': 'modular turn_turn and_all and_turn or_turn',
        'back_less': 'over_and back_part or_turn and_turn then_or_right or_all',
        'projection': 'back_less back_more through_def or_turn',
        'filled': 'solutions_def over_only then_assoc',
        'round': 'filled projection',
        'through_two': 'through_def turn_then then_assoc'}),
    'relations/most_general': dict(constant='all', on=['relations/solutions'], use='round through_two', about='''Why unification can go one variable at a time, for any relations.

a = b is an equation. Every solution goes through the map e, and what is left, e(a) = e(b), has m as its most general solution: its
solutions are exactly what goes through m. Then the solutions of a = b are exactly what goes through e and then m.
In unification e fills in one variable, and this is one step of an induction over the rounds. In a category it says that weak
coequalizers compose. "Weak", because it doesn't say that there is only one way through.
The maps are only(e) and only(m), for any relations e and m: every map is of that form.''', axioms='''
        goes_through : and(through(only(e)), solutions(a, b)) = solutions(a, b)
        the_rest     : solutions(then(only(e), a), then(only(e), b)) = through(only(m))''', goals='''
        most_general : solutions(a, b) = through(then(only(m), only(e)))'''),
    'relations/repeat': dict(constant='all', on=['relations/inside'], about='''Doing R again and again, for every relation R, and induction as an equation.

star(R)   from x one gets to y in some number of steps of R, or none
The axioms are Pratt's (action logic, 1990). The last one, star_inside, is induction: what every step keeps, all steps keep.''', axioms='''
        star_start  : or(same, star(X)) = star(X)
        star_part   : or(X, star(X)) = star(X)
        star_two    : or(then(star(X), star(X)), star(X)) = star(X)
        star_grow   : or(star(X), star(or(X, Y))) = star(or(X, Y))
        star_inside : star(inside(X, X)) = inside(X, X)''', goals='''
        star_twice  : then(star(X), star(X)) = star(X)
        star_make   : or(star(X), inside(star(X), star(X))) = inside(star(X), star(X))
        star_use    : or(inside(star(X), star(X)), star(X)) = star(X)
        star_self   : inside(star(X), star(X)) = star(X)
        star_star   : star(star(X)) = star(X)
        star_back_start  : or(same, turn(star(X))) = turn(star(X))
        star_back_two    : then(turn(star(X)), turn(star(X))) = turn(star(X))
        star_back_make   : or(turn(star(X)), inside(turn(star(X)), turn(star(X)))) = inside(turn(star(X)), turn(star(X)))
        star_back_use    : or(inside(turn(star(X)), turn(star(X))), turn(star(X))) = turn(star(X))
        star_back_self   : inside(turn(star(X)), turn(star(X))) = turn(star(X))
        star_back_star   : star(turn(star(X))) = turn(star(X))
        star_back_part   : or(turn(X), turn(star(X))) = turn(star(X))
        turn_less   : or(star(turn(X)), turn(star(X))) = turn(star(X))
        turn_more   : or(turn(star(X)), star(turn(X))) = star(turn(X))
        turn_star   : star(turn(X)) = turn(star(X))
        kept        : or(star(and(X, inside(Y, Y))), inside(Y, Y)) = inside(Y, Y)
        any_kept    : or(then(Y, star(and(X, inside(Y, Y)))), Y) = Y
        alike_make  : or(alike(X), inside(alike(X), alike(X))) = inside(alike(X), alike(X))
        alike_use   : or(inside(alike(X), alike(X)), alike(X)) = alike(X)
        alike_star  : star(alike(X)) = alike(X)
        kept_alike  : or(star(and(X, alike(Y))), alike(Y)) = alike(Y)''', use_for={
        'star_twice': 'less_then star_start star_two same_then or_turn',
        'star_make': 'any_into star_two',
        'star_use': 'any_use star_start',
        'star_self': 'star_make star_use or_turn',
        'star_star': 'star_self star_inside',
        'star_back_start': 'star_start turn_or turn_same',
        'star_back_two': 'star_twice turn_then',
        'star_back_make': 'any_into star_back_two or_same',
        'star_back_use': 'any_use star_back_start',
        'star_back_self': 'star_back_make star_back_use or_turn',
        'star_back_star': 'star_back_self star_inside',
        'star_back_part': 'star_part turn_or',
        'turn_less': 'star_grow star_back_part star_back_star',
        'turn_more': 'turn_less turn_or turn_turn',
        'turn_star': 'turn_more turn_less or_turn',
        'kept': 'star_grow star_inside and_turn or_and or_turn',
        'any_kept': 'more_then inside_use kept or_turn or_assoc',
        'alike_make': 'any_into alike_twice',
        'alike_use': 'any_use alike_self',
        'alike_star': 'alike_make alike_use star_inside or_turn',
        'kept_alike': 'star_grow alike_star and_turn or_and or_turn'}),
    'relations/loops': dict(constant='all', on=['relations/repeat', 'relations/solutions'], about='''Loops, for all relations: do rounds of X, and then leave by Y.

loop(X, Y)     from x to y, if some rounds of X and then Y lead there
Seen as programs, X is the body and Y the way out. loop_kept is induction over the rounds: if every round and every way out keep what Z
relates to a state, so does the whole loop. For unification a state is an equation with the bindings so far, and Z is "is a solution of".''', defs='''
        loop        : loop(X, Y) = then(star(X), Y)
        opened      : opened(X) = or(same, then(X, star(X)))''', goals='''
        steps_less  : or(then(X, star(X)), star(X)) = star(X)
        steps_then  : or(then(star(X), then(X, star(X))), star(X)) = star(X)
        steps_two   : or(then(then(X, star(X)), then(X, star(X))), then(X, star(X))) = then(X, star(X))
        opened_less : or(opened(X), star(X)) = star(X)
        opened_start : or(same, opened(X)) = opened(X)
        opened_part : or(X, opened(X)) = opened(X)
        opened_two  : or(then(opened(X), opened(X)), opened(X)) = opened(X)
        opened_make : or(opened(X), inside(opened(X), opened(X))) = inside(opened(X), opened(X))
        opened_use  : or(inside(opened(X), opened(X)), opened(X)) = opened(X)
        opened_star : star(opened(X)) = opened(X)
        opened_all  : or(star(X), opened(X)) = opened(X)
        star_opened : star(X) = opened(X)
        star_open   : star(X) = or(same, then(X, star(X)))
        loop_open   : loop(X, Y) = or(Y, then(X, loop(X, Y)))
        loop_rounds : or(loop(and(X, alike(Z)), and(Y, alike(Z))), then(alike(Z), and(Y, alike(Z)))) = then(alike(Z), and(Y, alike(Z)))
        loop_out    : or(then(alike(Z), and(Y, alike(Z))), alike(Z)) = alike(Z)
        loop_kept   : or(loop(and(X, alike(Z)), and(Y, alike(Z))), alike(Z)) = alike(Z)''', use_for={
        'steps_less': 'less_then star_part star_twice',
        'steps_then': 'more_then steps_less star_twice or_turn',
        'steps_two': 'more_then steps_then then_assoc',
        'opened_less': 'opened_def steps_less star_start or_assoc or_turn',
        'opened_start': 'opened_def or_assoc or_same',
        'opened_part': 'opened_def more_then star_start then_same or_assoc or_turn',
        'opened_two': 'opened_def then_or then_or_right same_then then_same steps_two or_assoc or_turn or_same',
        'opened_make': 'any_into opened_two',
        'opened_use': 'any_use opened_start',
        'opened_star': 'opened_make opened_use star_inside or_turn',
        'opened_all': 'star_grow opened_part opened_star',
        'star_opened': 'opened_all opened_less or_turn',
        'star_open': 'star_opened opened_def',
        'loop_open': 'loop_def star_open then_or same_then then_assoc',
        'loop_rounds': 'loop_def less_then kept_alike',
        'loop_out': 'more_then alike_twice and_turn or_and or_turn or_assoc',
        'loop_kept': 'loop_rounds loop_out or_assoc or_turn'}),
    'relations/until': dict(constant='all', on=['relations/loops'], about='''A loop whose rounds give one value at most, and that leaves only where there is no round to do, gives one value at most.

until(X, Y)    do only(X) as long as there is a round to do, and then only(Y)       out(X, Y)  its way out
This is why a program that loops computes a map, whatever its rounds are.''', defs='''
        out         : out(X, Y) = and(only(Y), not(then(only(X), all)))
        until       : until(X, Y) = loop(only(X), out(X, Y))''', goals='''
        until_open  : until(X, Y) = or(out(X, Y), then(only(X), until(X, Y)))
        out_gap     : then(turn(only(X)), out(X, Y)) = not(all)
        out_gap_turn : then(turn(out(X, Y)), only(X)) = not(all)
        until_back  : or(then(turn(only(X)), until(X, Y)), until(X, Y)) = until(X, Y)
        until_turned : or(then(turn(until(X, Y)), only(X)), turn(until(X, Y))) = turn(until(X, Y))
        until_rounds : or(then(turn(until(X, Y)), star(only(X))), turn(until(X, Y))) = turn(until(X, Y))
        until_end   : or(then(turn(until(X, Y)), until(X, Y)), then(turn(until(X, Y)), out(X, Y))) = then(turn(until(X, Y)), out(X, Y))
        out_one     : or(then(turn(out(X, Y)), out(X, Y)), same) = same
        until_out   : then(turn(out(X, Y)), until(X, Y)) = then(turn(out(X, Y)), out(X, Y))
        until_out_turned : then(turn(until(X, Y)), out(X, Y)) = turn(then(turn(out(X, Y)), out(X, Y)))
        until_out_one : or(then(turn(until(X, Y)), out(X, Y)), same) = same
        until_one   : or(then(turn(until(X, Y)), until(X, Y)), same) = same''', use_for={
        'until_open': 'until_def loop_open',
        'out_gap': 'out_def gap', 'out_gap_turn': 'out_def gap_turn',
        'until_back': 'until_open out_gap then_or_right back_part or_none or_turn',
        'until_turned': 'until_back turn_then turn_or turn_turn',
        'until_rounds': 'any_in any_kept until_turned',
        'until_end': 'until_def loop_def until_rounds less_then then_assoc',
        'out_one': 'out_def only_less',
        'until_out': 'until_open then_or_right then_assoc out_gap_turn none_then or_none',
        'until_out_turned': 'until_out turn_then turn_turn',
        'until_out_one': 'until_out_turned out_one turn_or turn_same',
        'until_one': 'until_end until_out_one or_assoc or_turn'}),
    'relations/pairs': dict(constant='all', on=['relations/solutions'], about='''Pairs, for any relations. After Tarski and Givant (1987): two projections are all that is needed.

p left x      x is the first half of the pair p         p right y     y is the second half
fork(R, S)    from x to the pair of what R gives and what S gives''', axioms='''
        left_one   : only(left) = left
        right_one  : only(right) = right
        every_pair : then(turn(left), right) = all
        pair_once  : or(and(then(left, turn(left)), then(right, turn(right))), same) = same''', defs='''
        fork       : fork(X, Y) = and(then(X, turn(left)), then(Y, turn(right)))''', goals='''
        modular_back : or(and(turn(then(Y, X)), turn(Z)), turn(then(and(Y, then(Z, turn(X))), X))) = turn(then(and(Y, then(Z, turn(X))), X))
        modular_turned : or(and(then(Y, X), Z), then(and(Y, then(Z, turn(X))), X)) = then(and(Y, then(Z, turn(X))), X)
        turned_less : or(then(and(then(Z, turn(only(X))), Y), only(X)), then(Y, only(X))) = then(Y, only(X))
        turned_part : or(then(then(Z, turn(only(X))), only(X)), Z) = Z
        turned_part_less : or(then(and(then(Z, turn(only(X))), Y), only(X)), Z) = Z
        turned_both : or(then(and(then(Z, turn(only(X))), Y), only(X)), and(Z, then(Y, only(X)))) = and(Z, then(Y, only(X)))
        projection_turned : then(and(then(Z, turn(only(X))), Y), only(X)) = and(Z, then(Y, only(X)))
        other_pair : then(turn(right), left) = all
        fork_left  : then(fork(X, Y), left) = and(X, then(Y, all))
        fork_right : then(fork(X, Y), right) = and(then(X, all), Y)
        fork_after : then(only(Z), fork(X, Y)) = fork(then(only(Z), X), then(only(Z), Y))
        fork_part  : or(fork(X, Y), then(X, turn(left))) = then(X, turn(left))
        fork_part_right : or(fork(X, Y), then(Y, turn(right))) = then(Y, turn(right))
        there_back : or(then(turn(then(only(X), Y)), then(only(X), Y)), then(turn(Y), Y)) = then(turn(Y), Y)
        fork_left_one : or(then(turn(fork(only(X), Y)), fork(only(X), Y)), then(left, turn(left))) = then(left, turn(left))
        fork_right_one : or(then(turn(fork(X, only(Y))), fork(X, only(Y))), then(right, turn(right))) = then(right, turn(right))
        fork_both  : or(then(turn(fork(only(X), only(Y))), fork(only(X), only(Y))), and(then(left, turn(left)), then(right, turn(right)))) = and(then(left, turn(left)), then(right, turn(right)))
        fork_one   : or(then(turn(fork(only(X), only(Y))), fork(only(X), only(Y))), same) = same''', use_for={
        'modular_back': 'modular turn_turn turn_then turn_and',
        'modular_turned': 'modular_back turn_turn turn_and turn_or',
        'turned_less': 'then_or or_and and_turn or_turn',
        'turned_part': 'only_one then_assoc then_or_right then_same',
        'turned_part_less': 'turned_part then_or or_and or_turn or_assoc',
        'turned_both': 'over_and turned_less turned_part_less',
        'projection_turned': 'modular_turned turned_both and_turn or_turn',
        'other_pair': 'every_pair turn_then turn_turn turn_all',
        'fork_left': 'fork_def left_one projection_turned other_pair then_assoc',
        'fork_right': 'fork_def right_one projection_turned every_pair then_assoc and_turn',
        'fork_after': 'fork_def over_only then_assoc',
        'fork_part': 'fork_def or_and or_turn',
        'fork_part_right': 'fork_def or_and or_turn and_turn',
        'there_back': 'back_part turn_then then_assoc then_or_right',
        'fork_left_one': 'fork_part both_less there_back turn_turn or_turn or_assoc',
        'fork_right_one': 'fork_part_right both_less there_back turn_turn or_turn or_assoc',
        'fork_both': 'fork_left_one fork_right_one over_and',
        'fork_one': 'fork_both pair_once or_turn or_assoc'}),
    'relations/fixed': dict(constant='all', on=['relations/pairs'], about='''Relations that give the same for every x, and maps made from maps.

then(all, R)   gives everything that R gives anywhere, for every x. If R gives one thing only, this is a constant''', goals='''
        fixed_twice : then(all, then(all, X)) = then(all, X)
        fixed_back  : or(then(Y, then(all, X)), then(all, X)) = then(all, X)
        fixed_less  : or(then(Y, and(then(all, X), Z)), and(then(all, X), then(Y, Z))) = and(then(all, X), then(Y, Z))
        fixed_reach : or(and(then(all, X), then(Y, Z)), then(Y, and(Z, then(turn(Y), then(all, X))))) = then(Y, and(Z, then(turn(Y), then(all, X))))
        fixed_inner : or(and(Z, then(turn(Y), then(all, X))), and(then(all, X), Z)) = and(then(all, X), Z)
        fixed_more  : or(and(then(all, X), then(Y, Z)), then(Y, and(then(all, X), Z))) = then(Y, and(then(all, X), Z))
        fixed_over  : then(Y, and(then(all, X), Z)) = and(then(all, X), then(Y, Z))
        fixed_fork  : then(Z, fork(then(all, X), Y)) = fork(then(all, X), then(Z, Y))
        fixed_two   : then(all, fork(then(all, X), then(all, Y))) = fork(then(all, X), then(all, Y))
        maps_then   : or(then(turn(then(only(X), only(Y))), then(only(X), only(Y))), same) = same
        apart_use   : or(then(X, not(then(turn(X), X))), not(X)) = not(X)
        then_apart  : or(not(same), not(then(turn(then(only(X), only(Y))), then(only(X), only(Y))))) = not(then(turn(then(only(X), only(Y))), then(only(X), only(Y))))
        then_apart_less : or(then(then(only(X), only(Y)), not(same)), not(then(only(X), only(Y)))) = not(then(only(X), only(Y)))
        only_then   : only(then(only(X), only(Y))) = then(only(X), only(Y))
        fork_apart  : or(not(same), not(then(turn(fork(only(X), only(Y))), fork(only(X), only(Y))))) = not(then(turn(fork(only(X), only(Y))), fork(only(X), only(Y))))
        fork_apart_less : or(then(fork(only(X), only(Y)), not(same)), not(fork(only(X), only(Y)))) = not(fork(only(X), only(Y)))
        only_fork   : only(fork(only(X), only(Y))) = fork(only(X), only(Y))''', use_for={
        'fixed_twice': 'all_all then_assoc',
        'fixed_back': 'less_then or_all or_turn fixed_twice',
        'fixed_less': 'over_and over_less and_turn fixed_back or_turn or_assoc then_part or_and',
        'fixed_reach': 'modular and_turn',
        'fixed_inner': 'fixed_back over_and and_turn or_turn or_assoc or_and',
        'fixed_more': 'fixed_reach fixed_inner more_then then_or_right or_turn or_assoc',
        'fixed_over': 'fixed_less fixed_more or_turn',
        'fixed_fork': 'fork_def fixed_over then_assoc',
        'fixed_two': 'fixed_fork fixed_twice',
        'apart_use': 'then_left turn_turn',
        'then_apart': 'maps_then not_or or_turn not_and and_or and_turn or_and not_not',
        'then_apart_less': 'then_apart more_then apart_use or_assoc or_turn',
        'only_then': 'only_def then_apart_less not_or not_not and_turn or_turn',
        'fork_apart': 'fork_one not_or or_turn not_and and_or and_turn or_and not_not',
        'fork_apart_less': 'fork_apart more_then apart_use or_assoc or_turn',
        'only_fork': 'only_def fork_apart_less not_or not_not and_turn or_turn',
        'maps_then': 'there_back only_one or_assoc or_turn'}),
    'programs/run': dict(constant='same', on=['relations/fixed'], about='''The relation that a program computes. Programs are data: a program is one of the things that relations are about.

p run y       p is a pair of a program and an input, and the program ends on that input and gives y
computes(P)   from x to y, if a program that P gives for x, run on x, gives y. If P gives one program for every x, that is what it computes
x ends p      the program p ends on the input x
The program has to be written down: nothing here says which programs there are, only what running them means.''', axioms='''
        run_one    : only(run) = run''', defs='''
        computes   : computes(X) = then(fork(X, same), run)
        ends       : ends = then(turn(right), and(left, then(run, all)))''', goals='''
        same_only  : only(same) = same
        chosen     : then(fork(X, same), left) = X
        given      : then(fork(X, same), right) = and(then(X, all), same)
        fork_same_one : or(then(turn(fork(only(X), same)), fork(only(X), same)), same) = same
        computes_after : then(only(Y), computes(X)) = then(fork(then(only(Y), X), only(Y)), run)
        computes_all : or(computes(X), computes(or(X, Y))) = computes(or(X, Y))
        computes_one : or(then(turn(computes(only(X))), computes(only(X))), same) = same''', use_for={
        'same_only': 'only_def then_same same_then turn_same and_same not_not not_and or_same',
        'chosen': 'fork_left same_then and_all',
        'given': 'fork_right then_same and_turn',
        'fork_same_one': 'fork_one same_only',
        'computes_after': 'computes_def fork_after then_same then_assoc',
        'computes_all': 'computes_def fork_def then_or and_turn over_or or_assoc or_same or_turn',
        'computes_one': 'computes_def run_one there_back only_one or_turn or_assoc turn_then then_assoc fork_same_one then_or then_or_right same_then'}),
    'programs/compose': dict(constant='same', on=['programs/run'], about='''Programs made from programs, in three rules.

pev    from the pair of p and a, to the program that does on x what p does on the pair of a and x: p with its first input fixed
seq    from the pair of p and q, to the program that does p and then q
both   from the pair of p and q, to the program that gives the pair of what p gives and what q gives
Each gives one program for every pair. X and Y are any relations that pick programs.''', axioms='''
        pev_one    : only(pev) = pev
        seq_one    : only(seq) = seq
        both_one   : only(both) = both
        pev_some   : then(pev, all) = paired
        seq_some   : then(seq, all) = paired
        both_some  : then(both, all) = paired
        pev_run    : computes(then(fork(X, Y), pev)) = then(fork(X, fork(Y, same)), run)
        seq_run    : computes(then(fork(X, Y), seq)) = then(fork(Y, computes(X)), run)
        both_run   : computes(then(fork(X, Y), both)) = fork(computes(X), computes(Y))''', defs='''
        paired     : paired = and(then(left, all), then(right, all))''', goals='''
        halves_less : or(then(and(X, then(Y, all)), all), then(X, all)) = then(X, all)
        halves_less_right : or(then(and(X, then(Y, all)), all), then(Y, all)) = then(Y, all)
        halves_more : or(and(then(X, all), then(Y, all)), then(and(X, then(Y, all)), all)) = then(and(X, then(Y, all)), all)
        halves_all : and(then(X, all), then(Y, all)) = then(and(X, then(Y, all)), all)
        left_all   : then(then(fork(X, Y), left), all) = and(then(X, all), then(Y, all))
        right_all  : then(then(fork(X, Y), right), all) = and(then(X, all), then(Y, all))
        pair_all   : then(fork(only(X), only(Y)), paired) = and(then(only(X), all), then(only(Y), all))
        point_run  : then(fork(then(all, X), Y), run) = then(Y, computes(then(all, X)))''', use_for={
        'halves_less': 'less_then or_and or_turn',
        'halves_less_right': 'less_then or_and or_turn and_turn then_assoc all_all',
        'halves_more': 'modular_turned turn_all then_assoc all_all',
        'halves_all': 'halves_less halves_less_right halves_more over_and or_turn',
        'left_all': 'fork_left halves_all', 'right_all': 'fork_right halves_all and_turn',
        'pair_all': 'paired_def only_fork over_only left_all right_all then_assoc and_same',
        'point_run': 'computes_def fixed_fork then_same then_assoc'}),
    'programs/recursion': dict(constant='same', on=['programs/compose'], about='''The recursion theorem (Kleene): a program can use its own text. For every program there is one that does the same with itself as an input.

goal is any program. itself is a program with: itself on x is goal on the pair of itself and x.
It is Pavlovic's proof: double does goal on the pair of pev(a, a) and x, where a is its first input, and itself is pev(double, double).
Besides goal, three programs have to exist: for left, for right, and for pev. "one", "some" and "fixed" say that each is one program.''', axioms='''
        left_code_one : only(left_code) = left_code
        left_code_some : then(left_code, all) = all
        left_code_fixed : then(all, left_code) = left_code
        right_code_one : only(right_code) = right_code
        right_code_some : then(right_code, all) = all
        right_code_fixed : then(all, right_code) = right_code
        pev_code_one : only(pev_code) = pev_code
        pev_code_some : then(pev_code, all) = all
        pev_code_fixed : then(all, pev_code) = pev_code
        goal_one : only(goal) = goal
        goal_some : then(goal, all) = all
        goal_fixed : then(all, goal) = goal
        left_run   : computes(left_code) = left
        right_run  : computes(right_code) = right
        pev_code_run : computes(pev_code) = pev''', defs='''
        twin       : twin = then(fork(left_code, left_code), both)
        inner      : inner = then(fork(twin, pev_code), seq)
        own        : own = then(fork(inner, right_code), both)
        double     : double = then(fork(own, goal), seq)
        itself     : itself = then(fork(double, double), pev)''', goals='''
        twin_fork_one : only(fork(left_code, left_code)) = fork(left_code, left_code)
        twin_one : only(twin) = twin
        twin_some : then(twin, all) = all
        twin_fixed : then(all, twin) = twin
        inner_fork_one : only(fork(twin, pev_code)) = fork(twin, pev_code)
        inner_one : only(inner) = inner
        inner_some : then(inner, all) = all
        inner_fixed : then(all, inner) = inner
        own_fork_one : only(fork(inner, right_code)) = fork(inner, right_code)
        own_one : only(own) = own
        own_some : then(own, all) = all
        own_fixed : then(all, own) = own
        double_fork_one : only(fork(own, goal)) = fork(own, goal)
        double_one : only(double) = double
        double_some : then(double, all) = all
        double_fixed : then(all, double) = double
        itself_fork_one : only(fork(double, double)) = fork(double, double)
        itself_one : only(itself) = itself
        itself_some : then(itself, all) = all
        itself_fixed : then(all, itself) = itself
        twin_run   : computes(twin) = fork(left, left)
        inner_run  : computes(inner) = then(fork(left, left), pev)
        own_run    : computes(own) = fork(then(fork(left, left), pev), right)
        double_run : computes(double) = then(fork(goal, computes(own)), run)
        in_one     : only(fork(double, same)) = fork(double, same)
        in_left    : then(fork(double, same), left) = double
        in_right   : then(fork(double, same), right) = same
        in_twin    : then(fork(double, same), then(fork(left, left), pev)) = itself
        in_own     : then(fork(double, same), computes(own)) = fork(itself, same)
        in_goal    : then(fork(double, same), fork(goal, computes(own))) = fork(goal, fork(itself, same))
        itself_run : computes(itself) = then(fork(double, same), computes(double))
        recursion  : computes(itself) = then(fork(goal, fork(itself, same)), run)''', use_for={
        'twin_fork_one': 'only_fork left_code_one left_code_one',
        'twin_one': 'only_then twin_def twin_fork_one both_one',
        'twin_some': 'twin_def then_assoc both_some pair_all left_code_one left_code_one left_code_some left_code_some and_same',
        'twin_fixed': 'twin_def then_assoc fixed_two left_code_fixed left_code_fixed',
        'inner_fork_one': 'only_fork twin_one pev_code_one',
        'inner_one': 'only_then inner_def inner_fork_one seq_one',
        'inner_some': 'inner_def then_assoc seq_some pair_all twin_one pev_code_one twin_some pev_code_some and_same',
        'inner_fixed': 'inner_def then_assoc fixed_two twin_fixed pev_code_fixed',
        'own_fork_one': 'only_fork inner_one right_code_one',
        'own_one': 'only_then own_def own_fork_one both_one',
        'own_some': 'own_def then_assoc both_some pair_all inner_one right_code_one inner_some right_code_some and_same',
        'own_fixed': 'own_def then_assoc fixed_two inner_fixed right_code_fixed',
        'double_fork_one': 'only_fork own_one goal_one',
        'double_one': 'only_then double_def double_fork_one seq_one',
        'double_some': 'double_def then_assoc seq_some pair_all own_one goal_one own_some goal_some and_same',
        'double_fixed': 'double_def then_assoc fixed_two own_fixed goal_fixed',
        'itself_fork_one': 'only_fork double_one double_one',
        'itself_one': 'only_then itself_def itself_fork_one pev_one',
        'itself_some': 'itself_def then_assoc pev_some pair_all double_one double_one double_some double_some and_same',
        'itself_fixed': 'itself_def then_assoc fixed_two double_fixed double_fixed',
        'twin_run': 'twin_def both_run left_run',
        'inner_run': 'inner_def seq_run point_run pev_code_fixed pev_code_run twin_run',
        'own_run': 'own_def both_run inner_run right_run',
        'double_run': 'double_def seq_run',
        'in_one': 'only_fork double_one same_only',
        'in_left': 'fork_left same_then and_all chosen',
        'in_right': 'given double_some and_turn and_all',
        'in_twin': 'itself_def in_one fork_after in_left then_assoc',
        'in_own': 'own_run fork_after in_one in_twin in_right',
        'in_goal': 'fixed_fork goal_fixed in_own',
        'itself_run': 'itself_def pev_run point_run double_fixed',
        'recursion': 'itself_run double_run in_goal then_assoc'}),
    'programs/loops': dict(constant='same', on=['programs/compose', 'relations/loops'], about='''A choice between two programs, and programs that loop, with one rule for each.

when(yes)  from the pair of yes and x to x. The same for no
pick       from the pair of p and q, to the program that on (yes, x) does p on x, and on (no, x) does q on x
repeat     from p, to the program that does p again and again: p gives (yes, the next state) to go on, or (no, the answer) to stop
round and leave are for any program at once: they go from the pair of p and a state to the pair of p and the next one, or to the answer.
body is any program. repeat_body says that repeat(body) does the rounds of body and nothing else, so induction over rounds is for programs too.''', axioms='''
        pick_one    : only(pick) = pick
        pick_some   : then(pick, all) = paired
        pick_run    : computes(then(fork(X, Y), pick)) = or(and(then(fork(X, when(yes)), run), then(Y, all)), and(then(fork(Y, when(no)), run), then(X, all)))
        repeat_one  : only(repeat) = repeat
        repeat_some : then(repeat, all) = all
        repeat_run  : computes(then(X, repeat)) = then(fork(X, same), loop(round, leave))
        body_one    : only(body) = body
        body_some   : then(body, all) = all
        body_fixed  : then(all, body) = body''', defs='''
        when        : when(X) = and(right, then(left, then(turn(X), all)))
        round       : round = fork(left, then(run, when(yes)))
        leave       : leave = then(run, when(no))
        held        : held = fork(body, same)
        step        : step = then(computes(body), when(yes))
        stop        : stop = then(computes(body), when(no))
        trail       : trail = then(star(step), held)
        ahead       : ahead = then(held, star(round))''', goals='''
        held_one    : only(held) = held
        held_run    : then(held, run) = computes(body)
        held_left   : then(held, left) = body
        held_round  : then(held, round) = fork(body, step)
        step_held   : then(step, held) = fork(body, step)
        star_more   : or(then(star(X), X), star(X)) = star(X)
        trail_held  : or(held, trail) = trail
        trail_round : then(trail, round) = then(then(star(step), step), held)
        trail_less  : or(then(trail, round), trail) = trail
        trail_rounds : or(then(trail, star(round)), trail) = trail
        ahead_less  : or(ahead, trail) = trail
        ahead_held  : or(held, ahead) = ahead
        ahead_step  : or(then(step, ahead), ahead) = ahead
        ahead_turned : or(then(turn(ahead), turn(step)), turn(ahead)) = turn(ahead)
        ahead_back  : or(then(turn(ahead), turn(star(step))), turn(ahead)) = turn(ahead)
        ahead_steps : or(then(star(step), ahead), ahead) = ahead
        trail_ahead : or(trail, ahead) = ahead
        same_way    : then(held, star(round)) = then(star(step), held)
        held_leave  : then(held, leave) = stop
        repeat_body : computes(then(body, repeat)) = loop(step, stop)''', use_for={
        'held_one': 'held_def only_fork body_one same_only',
        'held_run': 'held_def computes_def', 'held_left': 'held_def chosen',
        'held_round': 'held_one round_def fork_after held_left held_run then_assoc step_def',
        'step_held': 'held_def fixed_fork body_fixed then_same',
        'star_more': 'more_then star_part star_twice or_turn',
        'trail_held': 'trail_def star_start less_then same_then',
        'trail_round': 'trail_def held_round step_held then_assoc',
        'trail_less': 'trail_round star_more less_then trail_def',
        'trail_rounds': 'any_in any_kept trail_less',
        'ahead_less': 'ahead_def trail_held trail_rounds less_then or_assoc or_turn',
        'ahead_held': 'ahead_def star_start more_then then_same',
        'ahead_step': 'ahead_def held_round step_held then_assoc steps_less more_then',
        'ahead_turned': 'ahead_step turn_or turn_then',
        'ahead_back': 'any_in any_kept ahead_turned turn_star',
        'ahead_steps': 'ahead_back turn_or turn_then turn_turn',
        'trail_ahead': 'trail_def ahead_held ahead_steps more_then or_assoc or_turn',
        'same_way': 'trail_ahead ahead_less trail_def ahead_def or_turn',
        'held_leave': 'leave_def stop_def held_run then_assoc',
        'repeat_body': 'repeat_run held_def loop_def same_way held_leave then_assoc'}),
    'programs/yields': dict(constant='same', on=['programs/recursion', 'programs/loops'], about='''Programs that let things out: a program lets out what it gives on any input. So an input is a moment, and a program is a set (Turchin, 1983).

yields    from a program to everything that it gives on some input
silent    a program that never gives anything. So it lets out nothing
two_of    from the pair of x and y, to a program that lets out x and y: on yes it gives x, and on no it gives y
union_of  from a program g, to one that lets out what the things that g lets out let out: on (i, j) it runs g on i, and what that gives on j
two_code and union_code are the texts of these programs, made with the rules of programs/compose and programs/loops.
run_code is a program that runs others, an interpreter. pev_on is pev_run for any input, not only for the thing that the program was made from.
fork_match is an axiom of fork algebras: two pairs are the same if both halves are.''', defs='''
        any_input  : any_input = fork(same, all)
        yields     : yields = then(any_input, run)
        chooser    : chooser = then(fork(left_code, right_code), pick)
        swapping   : swapping = then(fork(right_code, left_code), both)
        two_code   : two_code = then(fork(swapping, chooser), seq)
        two_of     : two_of = then(fork(two_code, same), pev)
        second_left  : second_left = then(fork(right_code, left_code), seq)
        second_right : second_right = then(fork(right_code, right_code), seq)
        its_first  : its_first = then(fork(left_code, second_left), both)
        run_first  : run_first = then(fork(its_first, run_code), seq)
        first_done : first_done = then(fork(run_first, second_right), both)
        union_code : union_code = then(fork(first_done, run_code), seq)
        union_of   : union_of = then(fork(union_code, same), pev)''', axioms='''
        pev_on        : then(fork(then(fork(X, Y), pev), Z), run) = then(fork(X, fork(Y, Z)), run)
        fork_match    : then(fork(X, Y), turn(fork(Z, W))) = and(then(X, turn(Z)), then(Y, turn(W)))
        run_code_one  : only(run_code) = run_code
        run_code_some : then(run_code, all) = all
        run_code_fixed : then(all, run_code) = run_code
        run_code_run  : computes(run_code) = run
        silent_one    : only(silent) = silent
        silent_some   : then(silent, all) = all
        silent_fixed  : then(all, silent) = silent
        silent_run    : computes(silent) = not(all)
        yes_some      : then(yes, all) = all
        yes_fixed     : then(all, yes) = yes
        no_some       : then(no, all) = all
        no_fixed      : then(all, no) = no''', goals='''
        same_some        : then(same, all) = all
        chooser_fork_one : only(fork(left_code, right_code)) = fork(left_code, right_code)
        chooser_one      : only(chooser) = chooser
        chooser_some     : then(chooser, all) = all
        chooser_fixed    : then(all, chooser) = chooser
        swapping_fork_one : only(fork(right_code, left_code)) = fork(right_code, left_code)
        swapping_one     : only(swapping) = swapping
        swapping_some    : then(swapping, all) = all
        swapping_fixed   : then(all, swapping) = swapping
        two_code_fork_one : only(fork(swapping, chooser)) = fork(swapping, chooser)
        two_code_one     : only(two_code) = two_code
        two_code_some    : then(two_code, all) = all
        two_code_fixed   : then(all, two_code) = two_code
        two_of_fork_one  : only(fork(two_code, same)) = fork(two_code, same)
        two_of_one       : only(two_of) = two_of
        two_of_some      : then(two_of, all) = all
        second_left_fork_one : only(fork(right_code, left_code)) = fork(right_code, left_code)
        second_left_one  : only(second_left) = second_left
        second_left_some : then(second_left, all) = all
        second_left_fixed : then(all, second_left) = second_left
        second_right_fork_one : only(fork(right_code, right_code)) = fork(right_code, right_code)
        second_right_one : only(second_right) = second_right
        second_right_some : then(second_right, all) = all
        second_right_fixed : then(all, second_right) = second_right
        its_first_fork_one : only(fork(left_code, second_left)) = fork(left_code, second_left)
        its_first_one    : only(its_first) = its_first
        its_first_some   : then(its_first, all) = all
        its_first_fixed  : then(all, its_first) = its_first
        run_first_fork_one : only(fork(its_first, run_code)) = fork(its_first, run_code)
        run_first_one    : only(run_first) = run_first
        run_first_some   : then(run_first, all) = all
        run_first_fixed  : then(all, run_first) = run_first
        first_done_fork_one : only(fork(run_first, second_right)) = fork(run_first, second_right)
        first_done_one   : only(first_done) = first_done
        first_done_some  : then(first_done, all) = all
        first_done_fixed : then(all, first_done) = first_done
        union_code_fork_one : only(fork(first_done, run_code)) = fork(first_done, run_code)
        union_code_one   : only(union_code) = union_code
        union_code_some  : then(union_code, all) = all
        union_code_fixed : then(all, union_code) = union_code
        union_of_fork_one : only(fork(union_code, same)) = fork(union_code, same)
        union_of_one     : only(union_of) = union_of
        union_of_some    : then(union_of, all) = all
        chooser_yes      : then(fork(left_code, when(yes)), run) = then(when(yes), left)
        chooser_no       : then(fork(right_code, when(no)), run) = then(when(no), right)
        chooser_run      : computes(chooser) = or(then(when(yes), left), then(when(no), right))
        swapping_run     : computes(swapping) = fork(right, left)
        two_code_run     : computes(two_code) = then(fork(right, left), computes(chooser))
        swap_turned      : turn(fork(right, left)) = fork(right, left)
        swap_fork        : then(fork(X, Y), fork(right, left)) = fork(Y, X)
        both_up          : or(then(X, Y), then(or(X, W), or(Y, Z))) = then(or(X, W), or(Y, Z))
        grow_right       : or(then(X, and(Y, Z)), then(X, Z)) = then(X, Z)
        grow_left        : or(then(and(X, W), Z), then(and(X, or(W, U)), Z)) = then(and(X, or(W, U)), Z)
        both_grow        : or(then(and(X, W), and(Y, Z)), then(and(X, or(W, U)), Z)) = then(and(X, or(W, U)), Z)
        column_whole     : then(all, turn(then(Y, all))) = turn(then(Y, all))
        column_reach     : or(then(X, turn(then(Y, all))), turn(then(Y, all))) = turn(then(Y, all))
        column_part      : or(then(X, turn(and(then(Y, all), Z))), then(X, turn(then(Y, all)))) = then(X, turn(then(Y, all)))
        middle_side      : or(then(X, turn(and(then(Y, all), Z))), turn(then(Y, all))) = turn(then(Y, all))
        middle_in        : or(then(X, and(then(Y, all), Z)), then(and(X, then(then(X, and(then(Y, all), Z)), turn(and(then(Y, all), Z)))), and(then(Y, all), Z))) = then(and(X, then(then(X, and(then(Y, all), Z)), turn(and(then(Y, all), Z)))), and(then(Y, all), Z))
        middle_out       : or(then(and(X, then(then(X, and(then(Y, all), Z)), turn(and(then(Y, all), Z)))), and(then(Y, all), Z)), then(and(X, turn(then(Y, all))), Z)) = then(and(X, turn(then(Y, all))), Z)
        middle_less      : or(then(X, and(then(Y, all), Z)), then(and(X, turn(then(Y, all))), Z)) = then(and(X, turn(then(Y, all))), Z)
        middle_flip      : or(turn(then(and(turn(Z), turn(then(Y, all))), turn(X))), turn(then(turn(Z), and(then(Y, all), turn(X))))) = turn(then(and(turn(Z), turn(then(Y, all))), turn(X)))
        middle_flip_right : turn(then(and(turn(Z), turn(then(Y, all))), turn(X))) = then(X, and(then(Y, all), Z))
        middle_flip_left : turn(then(turn(Z), and(then(Y, all), turn(X)))) = then(and(X, turn(then(Y, all))), Z)
        middle_more      : or(then(and(X, turn(then(Y, all))), Z), then(X, and(then(Y, all), Z))) = then(X, and(then(Y, all), Z))
        middle           : then(X, and(then(Y, all), Z)) = then(and(X, turn(then(Y, all))), Z)
        when_yes_turned  : turn(then(then(left, turn(yes)), all)) = then(yes, turn(left))
        when_no_turned   : turn(then(then(left, turn(no)), all)) = then(no, turn(left))
        all_in           : and(then(all, Y), then(X, Y)) = then(X, Y)
        yes_fork         : and(fork(all, same), then(yes, turn(left))) = fork(yes, same)
        no_fork          : and(fork(all, same), then(no, turn(left))) = fork(no, same)
        yes_when         : then(fork(all, same), when(yes)) = same
        no_when          : then(fork(all, same), when(no)) = same
        chooser_yields   : then(fork(all, same), computes(chooser)) = or(left, right)
        input_after_map  : then(only(X), any_input) = fork(only(X), then(only(X), all))
        made_yields      : then(two_of, yields) = then(fork(two_of, all), run)
        union_made_yields : then(union_of, yields) = then(fork(union_of, all), run)
        two_of_run       : then(fork(two_of, all), run) = then(any_input, computes(two_code))
        union_of_run     : then(fork(union_of, all), run) = then(any_input, computes(union_code))
        two_yields       : then(two_of, yields) = or(left, right)
        silent_yields    : then(silent, yields) = not(all)
        second_left_run  : computes(second_left) = then(right, left)
        second_right_run : computes(second_right) = then(right, right)
        its_first_run    : computes(its_first) = fork(left, then(right, left))
        run_first_run    : computes(run_first) = then(fork(left, then(right, left)), run)
        first_done_run   : computes(first_done) = fork(then(fork(left, then(right, left)), run), then(right, right))
        union_code_run   : computes(union_code) = then(fork(then(fork(left, then(right, left)), run), then(right, right)), run)
        on_left_turned   : turn(fork(then(left, X), right)) = fork(then(left, turn(X)), right)
        on_left_fork     : then(fork(X, Y), fork(then(left, Z), right)) = fork(then(X, Z), Y)
        regroup_a        : only(then(right, left)) = then(right, left)
        regroup_b        : only(fork(left, then(right, left))) = fork(left, then(right, left))
        regroup_c        : only(then(right, right)) = then(right, right)
        regroup_one      : only(fork(fork(left, then(right, left)), then(right, right))) = fork(fork(left, then(right, left)), then(right, right))
        regroup_fork     : then(fork(fork(left, then(right, left)), then(right, right)), fork(then(left, run), right)) = fork(then(fork(left, then(right, left)), run), then(right, right))
        and_turned_left  : then(and(X, Y), turn(left)) = and(then(X, turn(left)), then(Y, turn(left)))
        and_turned_right : then(and(X, Y), turn(right)) = and(then(X, turn(right)), then(Y, turn(right)))
        inner_turned     : turn(fork(then(left, right), right)) = and(then(left, then(turn(right), turn(left))), then(right, turn(right)))
        regroup_flat     : fork(fork(left, then(right, left)), then(right, right)) = and(and(then(left, then(turn(left), turn(left))), then(right, then(left, then(turn(right), turn(left))))), then(right, then(right, turn(right))))
        regroup_right    : then(right, and(X, Y)) = and(then(right, X), then(right, Y))
        regroup_turned   : turn(fork(then(left, left), fork(then(left, right), right))) = fork(fork(left, then(right, left)), then(right, right))
        all_reach        : or(X, then(X, all)) = then(X, all)
        fork_sides       : or(then(fork(X, Y), all), and(then(X, all), then(Y, all))) = then(fork(X, Y), all)
        fork_sides_less  : or(then(fork(X, Y), all), then(X, all)) = then(X, all)
        fork_sides_right : or(then(fork(X, Y), all), then(Y, all)) = then(Y, all)
        fork_sides_same  : then(fork(X, Y), all) = and(then(X, all), then(Y, all))
        all_turned       : then(all, turn(fork(X, Y))) = and(then(all, turn(X)), then(all, turn(Y)))
        regroup_input    : then(any_input, fork(fork(left, then(right, left)), then(right, right))) = fork(any_input, all)
        input_run        : then(fork(any_input, all), fork(then(left, run), right)) = fork(yields, all)
        union_inside     : then(any_input, computes(union_code)) = then(fork(yields, all), run)
        fork_input         : fork(X, all) = then(X, any_input)
        union_yields     : then(union_of, yields) = then(yields, yields)''', use_for={
        'same_some': 'same_then',
        'chooser_fork_one': 'only_fork left_code_one right_code_one same_only',
        'chooser_one': 'chooser_def only_then chooser_fork_one pick_one',
        'chooser_some': 'chooser_def then_assoc pick_some pair_all left_code_one right_code_one left_code_some right_code_some and_same same_only same_then and_all',
        'chooser_fixed': 'chooser_def then_assoc fixed_fork left_code_fixed right_code_fixed',
        'swapping_fork_one': 'only_fork right_code_one left_code_one same_only',
        'swapping_one': 'swapping_def only_then swapping_fork_one both_one',
        'swapping_some': 'swapping_def then_assoc both_some pair_all right_code_one left_code_one right_code_some left_code_some and_same same_only same_then and_all',
        'swapping_fixed': 'swapping_def then_assoc fixed_fork right_code_fixed left_code_fixed',
        'two_code_fork_one': 'only_fork swapping_one chooser_one same_only',
        'two_code_one': 'two_code_def only_then two_code_fork_one seq_one',
        'two_code_some': 'two_code_def then_assoc seq_some pair_all swapping_one chooser_one swapping_some chooser_some and_same same_only same_then and_all',
        'two_code_fixed': 'two_code_def then_assoc fixed_fork swapping_fixed chooser_fixed',
        'two_of_fork_one': 'only_fork two_code_one same_only same_only',
        'two_of_one': 'two_of_def only_then two_of_fork_one pev_one',
        'two_of_some': 'two_of_def then_assoc pev_some pair_all two_code_one same_only two_code_some same_some and_same same_only same_then and_all',
        'second_left_fork_one': 'only_fork right_code_one left_code_one same_only',
        'second_left_one': 'second_left_def only_then second_left_fork_one seq_one',
        'second_left_some': 'second_left_def then_assoc seq_some pair_all right_code_one left_code_one right_code_some left_code_some and_same same_only same_then and_all',
        'second_left_fixed': 'second_left_def then_assoc fixed_fork right_code_fixed left_code_fixed',
        'second_right_fork_one': 'only_fork right_code_one right_code_one same_only',
        'second_right_one': 'second_right_def only_then second_right_fork_one seq_one',
        'second_right_some': 'second_right_def then_assoc seq_some pair_all right_code_one right_code_one right_code_some right_code_some and_same same_only same_then and_all',
        'second_right_fixed': 'second_right_def then_assoc fixed_fork right_code_fixed right_code_fixed',
        'its_first_fork_one': 'only_fork left_code_one second_left_one same_only',
        'its_first_one': 'its_first_def only_then its_first_fork_one both_one',
        'its_first_some': 'its_first_def then_assoc both_some pair_all left_code_one second_left_one left_code_some second_left_some and_same same_only same_then and_all',
        'its_first_fixed': 'its_first_def then_assoc fixed_fork left_code_fixed second_left_fixed',
        'run_first_fork_one': 'only_fork its_first_one run_code_one same_only',
        'run_first_one': 'run_first_def only_then run_first_fork_one seq_one',
        'run_first_some': 'run_first_def then_assoc seq_some pair_all its_first_one run_code_one its_first_some run_code_some and_same same_only same_then and_all',
        'run_first_fixed': 'run_first_def then_assoc fixed_fork its_first_fixed run_code_fixed',
        'first_done_fork_one': 'only_fork run_first_one second_right_one same_only',
        'first_done_one': 'first_done_def only_then first_done_fork_one both_one',
        'first_done_some': 'first_done_def then_assoc both_some pair_all run_first_one second_right_one run_first_some second_right_some and_same same_only same_then and_all',
        'first_done_fixed': 'first_done_def then_assoc fixed_fork run_first_fixed second_right_fixed',
        'union_code_fork_one': 'only_fork first_done_one run_code_one same_only',
        'union_code_one': 'union_code_def only_then union_code_fork_one seq_one',
        'union_code_some': 'union_code_def then_assoc seq_some pair_all first_done_one run_code_one first_done_some run_code_some and_same same_only same_then and_all',
        'union_code_fixed': 'union_code_def then_assoc fixed_fork first_done_fixed run_code_fixed',
        'union_of_fork_one': 'only_fork union_code_one same_only same_only',
        'union_of_one': 'union_of_def only_then union_of_fork_one pev_one',
        'union_of_some': 'union_of_def then_assoc pev_some pair_all union_code_one same_only union_code_some same_some and_same same_only same_then and_all',
        'chooser_yes': 'left_code_fixed point_run left_run',
        'chooser_no': 'right_code_fixed point_run right_run',
        'chooser_run': 'chooser_def pick_run chooser_yes chooser_no left_code_some right_code_some and_all',
        'swapping_run': 'swapping_def both_run left_run right_run',
        'two_code_run': 'two_code_def seq_run chooser_fixed point_run swapping_run',
        'swap_turned': 'fork_def turn_and turn_then turn_turn and_turn',
        'swap_fork': 'swap_turned fork_match fork_def and_turn',
        'both_up': 'less_then more_then or_assoc or_turn',
        'grow_right': 'more_then or_and and_turn or_turn',
        'grow_left': 'less_then over_or',
        'both_grow': 'grow_right grow_left or_assoc or_turn',
        'column_whole': 'turn_then turn_all then_assoc all_all',
        'column_reach': 'column_whole less_then or_all or_turn',
        'column_part': 'turn_and more_then or_and and_turn or_turn',
        'middle_side': 'column_part column_reach or_assoc or_turn',
        'middle_in': 'modular_back modular_turned and_same',
        'middle_out': 'both_grow middle_side or_turn',
        'middle_less': 'middle_in middle_out or_assoc or_turn',
        'middle_flip': 'middle_less turn_or or_turn',
        'middle_flip_right': 'turn_then turn_and turn_turn and_turn',
        'middle_flip_left': 'turn_then turn_and turn_turn and_turn',
        'middle_more': 'middle_flip middle_flip_right middle_flip_left or_turn',
        'middle': 'middle_less middle_more or_turn',
        'when_yes_turned': 'turn_then turn_turn turn_all yes_fixed then_assoc',
        'when_no_turned': 'turn_then turn_turn turn_all no_fixed then_assoc',
        'all_in': 'less_then or_turn or_all and_or and_turn',
        'yes_fork': 'fork_def and_assoc and_turn all_in',
        'no_fork': 'fork_def and_assoc and_turn all_in',
        'yes_when': 'when_def middle when_yes_turned yes_fork fork_right yes_some and_all and_turn then_assoc',
        'no_when': 'when_def middle when_no_turned no_fork fork_right no_some and_all and_turn then_assoc',
        'chooser_yields': 'chooser_run then_or_right yes_when no_when then_assoc same_then',
        'input_after_map': 'any_input_def fork_after then_same',
        'made_yields': 'yields_def then_assoc input_after_map two_of_one two_of_some',
        'union_made_yields': 'yields_def then_assoc input_after_map union_of_one union_of_some',
        'two_of_run': 'two_of_def pev_on two_code_fixed point_run any_input_def',
        'union_of_run': 'union_of_def pev_on union_code_fixed point_run any_input_def',
        'two_yields': 'made_yields two_of_run two_code_run then_assoc any_input_def swap_fork chooser_yields',
        'silent_yields': 'yields_def silent_one silent_some then_assoc input_after_map silent_fixed point_run silent_run then_none',
        'second_left_run': 'second_left_def seq_run left_code_fixed point_run right_run left_run',
        'second_right_run': 'second_right_def seq_run right_code_fixed point_run right_run',
        'its_first_run': 'its_first_def both_run left_run second_left_run',
        'run_first_run': 'run_first_def seq_run run_code_fixed point_run its_first_run run_code_run',
        'first_done_run': 'first_done_def both_run run_first_run second_right_run',
        'union_code_run': 'union_code_def seq_run run_code_fixed point_run first_done_run run_code_run',
        'on_left_turned': 'fork_def turn_and turn_then turn_turn then_assoc',
        'on_left_fork': 'on_left_turned fork_match fork_def turn_then turn_turn then_assoc',
        'regroup_a': 'only_then left_one right_one',
        'regroup_b': 'only_fork left_one regroup_a',
        'regroup_c': 'only_then right_one',
        'regroup_one': 'only_fork regroup_b regroup_c',
        'regroup_fork': 'on_left_fork',
        'and_turned_left': 'left_one over_only turn_and turn_then turn_turn',
        'and_turned_right': 'right_one over_only turn_and turn_then turn_turn',
        'inner_turned': 'fork_def turn_and turn_then turn_turn then_assoc',
        'regroup_flat': 'fork_def and_turned_left then_assoc',
        'regroup_right': 'right_one over_only',
        'regroup_turned': 'regroup_flat inner_turned regroup_right fork_def turn_and turn_then turn_turn then_assoc and_assoc',
        'all_reach': 'then_or_right or_all then_same or_turn',
        'fork_sides': 'left_all then_or_right or_all or_turn then_assoc',
        'fork_sides_less': 'fork_part less_then then_assoc all_reach more_then left_all or_turn or_all or_assoc',
        'fork_sides_right': 'fork_part_right less_then then_assoc all_reach more_then or_turn or_all or_assoc',
        'fork_sides_same': 'fork_sides fork_sides_less fork_sides_right over_and',
        'all_turned': 'fork_sides_same turn_all turn_then turn_turn turn_and',
        'regroup_input': 'regroup_turned fork_match any_input_def all_turned same_then turn_then fork_def and_turned_left then_assoc and_assoc',
        'input_run': 'on_left_fork yields_def',
        'union_inside': 'union_code_run regroup_fork regroup_input input_run then_assoc',
        'fork_input': 'fork_def any_input_def fixed_over same_then and_turn',
        'union_yields': 'union_made_yields union_of_run union_inside fork_input yields_def then_assoc'}),
    'programs/invariants': dict(constant='same', on=['programs/loops'], about='''Induction for programs that loop: what every round keeps, and the way out keeps, the program keeps.

kept is any relation, from anything to states. alike(kept) says that kept relates the same things to both. For unification kept is "is a
solution of": if a round doesn't change which substitutions are solutions, then the answer has the solutions of the question.''', axioms='''
        step_keeps  : or(step, alike(kept)) = alike(kept)
        stop_keeps  : or(stop, alike(kept)) = alike(kept)''', goals='''
        steps_keep  : or(star(step), alike(kept)) = alike(kept)
        rounds_keep : or(loop(step, stop), then(alike(kept), stop)) = then(alike(kept), stop)
        out_keeps   : or(then(alike(kept), stop), alike(kept)) = alike(kept)
        repeat_keeps : or(computes(then(body, repeat)), alike(kept)) = alike(kept)
        repeat_back : or(turn(computes(then(body, repeat))), alike(kept)) = alike(kept)
        answer_has_all : or(then(kept, computes(then(body, repeat))), kept) = kept
        answer_has_no_more : or(then(kept, turn(computes(then(body, repeat)))), kept) = kept''', use_for={
        'steps_keep': 'star_grow step_keeps alike_star',
        'rounds_keep': 'loop_def less_then steps_keep',
        'out_keeps': 'more_then stop_keeps alike_twice or_assoc or_turn',
        'repeat_keeps': 'repeat_body rounds_keep out_keeps or_assoc or_turn',
        'repeat_back': 'repeat_keeps alike_turn turn_or',
        'answer_has_all': 'more_then repeat_keeps any_carried or_assoc or_turn',
        'answer_has_no_more': 'more_then repeat_back any_carried or_assoc or_turn'}),
    'programs/halting': dict(constant='same', on=['programs/run', 'relations/diagonal'], use='diagonal', about='''The halting problem, as one case of relations/diagonal: no program p ends on exactly the programs that don't end on themselves.

x ends p says that the program p ends on the input x. outside(ends) holds of the x that don't end on themselves. Nothing about programs is
used but that they are data. Russell's paradox is the same theorem with "is a member of" in the place of "ends".''', goals='''
        halting : then(all, differ(ends, outside(ends))) = all'''),
    'relations/graphs': dict(constant='all', on=['relations/fixed'], about='''When two maps give the same, for any maps.

agree: where two maps have a common value, they are the same map. twins(G, X, Y) are the values of X and Y at the places where they give
things that G can't tell apart. "G can't tell apart" is alike(turn(G)), from relations/inside: for sets it is "have the same members".''', goals='''
        reach_back  : or(and(then(Z, all), X), then(Z, then(turn(Z), X))) = then(Z, then(turn(Z), X))
        common_less : or(then(turn(and(X, Y)), X), then(turn(X), X)) = then(turn(X), X)
        common_one  : or(then(turn(and(only(X), Y)), only(X)), same) = same
        common_back : or(then(and(only(X), Y), then(turn(and(only(X), Y)), only(X))), and(only(X), Y)) = and(only(X), Y)
        agree_common : or(and(solutions(only(X), Y), only(X)), and(only(X), Y)) = and(only(X), Y)
        agree_part  : or(and(solutions(only(X), Y), only(X)), Y) = Y
        agree_less  : or(and(solutions(only(X), Y), only(X)), and(solutions(only(X), Y), Y)) = and(solutions(only(X), Y), Y)
        solutions_turn : solutions(X, Y) = solutions(Y, X)
        agree       : and(solutions(only(X), only(Y)), only(X)) = and(solutions(only(X), only(Y)), only(Y))
        row_turned  : turn(then(and(then(Z, all), X), Y)) = turn(and(then(Z, all), then(X, Y)))
        row_then    : then(and(then(Z, all), X), Y) = and(then(Z, all), then(X, Y))
        near        : or(and(X, same), then(X, turn(X))) = then(X, turn(X))
        place_less  : or(and(X, same), same) = same
        place_reach : or(and(X, same), then(and(X, same), turn(and(X, same)))) = then(and(X, same), turn(and(X, same)))
        place_back  : or(then(and(X, same), turn(and(X, same))), turn(and(X, same))) = turn(and(X, same))
        place_part  : or(and(X, same), turn(and(X, same))) = turn(and(X, same))
        place_turn  : turn(and(X, same)) = and(X, same)
        placed      : then(and(then(Z, all), same), Y) = and(then(Z, all), Y)
        row_moved   : then(turn(and(then(Z, all), X)), Y) = then(turn(X), and(then(Z, all), Y))
        part_maps   : or(then(turn(and(only(X), Y)), and(only(X), Y)), same) = same
        part_apart  : or(not(same), not(then(turn(and(only(X), Y)), and(only(X), Y)))) = not(then(turn(and(only(X), Y)), and(only(X), Y)))
        part_apart_less : or(then(and(only(X), Y), not(same)), not(and(only(X), Y))) = not(and(only(X), Y))
        only_part_of : only(and(only(X), Y)) = and(only(X), Y)''', use_for={
        'reach_back': 'modular and_turn and_all',
        'common_less': 'less_then turn_and turn_or or_and or_turn',
        'common_one': 'common_less only_one or_assoc or_turn',
        'common_back': 'common_one more_then then_same',
        'agree_common': 'reach_back common_back solutions_def or_assoc or_turn',
        'agree_part': 'agree_common or_and and_turn or_turn or_assoc',
        'agree_less': 'over_and agree_part or_and or_turn',
        'agree': 'agree_less solutions_turn or_turn',
        'row_turned': 'turn_and turn_then turn_all fixed_over',
        'row_then': 'row_turned turn_turn',
        'near': 'modular then_same then_part and_turn or_turn or_assoc',
        'place_less': 'or_and and_turn or_turn',
        'place_reach': 'near and_assoc and_same',
        'place_back': 'place_less less_then same_then or_turn',
        'place_part': 'place_reach place_back or_assoc or_turn',
        'place_turn': 'place_part turn_or turn_turn or_turn',
        'placed': 'row_then same_then',
        'row_moved': 'placed place_turn turn_then then_assoc',
        'part_maps': 'only_less',
        'part_apart': 'part_maps not_or or_turn not_and and_or and_turn or_and not_not',
        'part_apart_less': 'part_apart more_then apart_use or_assoc or_turn',
        'only_part_of': 'only_def part_apart_less not_or not_not and_turn or_turn',
        'solutions_turn': 'solutions_def and_turn'}),
    'terms/filling': dict(constant='same', on=['relations/graphs'], about='''Filling in one variable changes nothing for a substitution that is a solution already.

act    from the pair of a substitution s and a term u, to s(u)        after  from the pair of s and e, to the substitution s(e( ))
bind   from the pair of a variable x and a term v, to the substitution that puts v for x and leaves the other variables
gives  from a substitution s to the pairs of a variable y and s(y)
Everything here goes from a pair of a substitution s and a pair (x, v). good holds where s(x) = s(v). refilled is s after x := v.
The theorem: where s is good, refilled is s. Terms don't appear: a substitution is known by what it gives for variables, as a set is by
its members (exact; what gives nothing is no substitution), and x is the only variable where the two could differ. So no induction over terms is needed.''', axioms='''
        act_one     : only(act) = act
        after_one   : only(after) = after
        bind_one    : only(bind) = bind
        exact       : or(and(alike(turn(gives)), then(gives, all)), same) = same
        after_gives : then(after, subst) = after
        gives_var   : and(then(left, gives), here) = fork(var, at_var)
        refilled_gives : then(refilled, gives) = or(and(and(then(left, gives), then(binding, all)), not(here)), fork(var, at_val))
        refilled_some : then(refilled, all) = then(at_val, all)''', defs='''
        subst       : subst = and(then(gives, all), same)
        binding     : binding = and(right, then(then(right, bind), all))
        var         : var = then(binding, left)
        val         : val = then(binding, right)
        at_var      : at_var = then(fork(left, var), act)
        at_val      : at_val = then(fork(left, val), act)
        good        : good = solutions(at_var, at_val)
        here        : here = then(var, turn(left))
        refilled    : refilled = then(fork(left, then(right, bind)), after)
        part        : part = and(good, refilled)
        twin        : twin = then(turn(part), left)''', goals='''
        binding_one : only(binding) = binding
        var_one     : only(var) = var
        val_one     : only(val) = val
        at_var_one  : only(at_var) = at_var
        at_val_one  : only(at_val) = at_val
        refilled_one : only(refilled) = refilled
        good_row    : then(good, all) = good
        good_agree  : and(good, at_var) = and(good, at_val)
        good_fork   : and(good, fork(X, Y)) = fork(X, and(good, Y))
        good_same   : and(good, fork(var, at_var)) = and(good, fork(var, at_val))
        good_val    : or(good, then(at_val, all)) = then(at_val, all)
        fork_all    : or(then(fork(X, Y), Z), then(Y, all)) = then(Y, all)
        val_bound   : or(then(at_val, all), then(binding, all)) = then(binding, all)
        good_bound  : and(good, then(binding, all)) = good
        old_gives   : then(left, gives) = or(fork(var, at_var), and(then(left, gives), not(here)))
        old_good    : and(good, then(left, gives)) = or(and(good, fork(var, at_val)), and(good, and(then(left, gives), not(here))))
        new_rest    : and(good, and(and(then(left, gives), then(binding, all)), not(here))) = and(good, and(then(left, gives), not(here)))
        new_good    : and(good, then(refilled, gives)) = or(and(good, fork(var, at_val)), and(good, and(then(left, gives), not(here))))
        good_gives  : and(good, then(refilled, gives)) = and(good, then(left, gives))
        twin_gives  : then(twin, gives) = then(turn(refilled), and(good, then(left, gives)))
        twin_less   : or(then(twin, gives), gives) = gives
        twin_back   : then(turn(twin), gives) = then(turn(left), and(good, then(refilled, gives)))
        twin_back_less : or(then(turn(twin), gives), gives) = gives
        twin_in     : or(turn(twin), inside(turn(gives), turn(gives))) = inside(turn(gives), turn(gives))
        twin_in_back : or(twin, inside(turn(gives), turn(gives))) = inside(turn(gives), turn(gives))
        twin_alike  : or(twin, alike(turn(gives))) = alike(turn(gives))
        refilled_sub : then(refilled, subst) = refilled
        part_sub    : then(part, subst) = part
        twin_sub    : then(subst, twin) = twin
        twin_some   : or(twin, then(gives, all)) = then(gives, all)
        twin_both   : or(twin, and(alike(turn(gives)), then(gives, all))) = and(alike(turn(gives)), then(gives, all))
        twin_same   : or(twin, same) = same
        part_all    : then(part, all) = good
        part_less   : or(and(good, left), part) = part
        good_left   : then(and(good, left), all) = good
        good_part   : or(and(good, left), refilled) = refilled
        good_common : or(and(good, left), and(refilled, left)) = and(refilled, left)
        good_solves : or(good, solutions(refilled, left)) = solutions(refilled, left)
        both_agree  : and(solutions(refilled, left), refilled) = and(solutions(refilled, left), left)
        good_within : and(good, solutions(refilled, left)) = good
        refilled_same : and(good, refilled) = and(good, left)''', use_for={
        'binding_one': 'binding_def right_one only_part_of',
        'var_one': 'var_def binding_one left_one only_then', 'val_one': 'val_def binding_one right_one only_then',
        'at_var_one': 'at_var_def left_one var_one act_one only_fork only_then',
        'at_val_one': 'at_val_def left_one val_one act_one only_fork only_then',
        'refilled_one': 'refilled_def left_one right_one bind_one after_one only_fork only_then',
        'good_row': 'good_def solutions_def then_assoc all_all',
        'good_agree': 'good_def agree at_var_one at_val_one',
        'good_fork': 'fork_def good_row row_then and_assoc and_turn',
        'good_same': 'good_fork good_agree',
        'good_val': 'good_def solutions_def less_then or_and and_turn or_turn',
        'fork_all': 'fork_part_right less_then more_then then_assoc or_all or_turn or_assoc',
        'val_bound': 'at_val_def val_def fork_all then_assoc more_then or_all or_turn or_assoc',
        'good_bound': 'good_val val_bound or_assoc and_or and_turn or_turn',
        'old_gives': 'gives_var halves',
        'old_good': 'old_gives over_or good_same',
        'new_rest': 'good_bound and_assoc and_turn',
        'new_good': 'refilled_gives over_or new_rest or_turn',
        'good_gives': 'old_good new_good',
        'twin_gives': 'twin_def part_def good_row row_moved then_assoc',
        'twin_less': 'twin_gives good_gives refilled_one back_part more_then or_and and_turn or_turn or_assoc',
        'twin_back': 'twin_def part_def good_row row_then turn_then turn_turn then_assoc',
        'twin_back_less': 'twin_back good_gives left_one back_part more_then or_and and_turn or_turn or_assoc',
        'twin_in': 'twin_less turn_or turn_then inside_make inside_grow or_turn or_assoc',
        'twin_in_back': 'twin_back_less turn_or turn_then turn_turn inside_make inside_grow or_turn or_assoc',
        'twin_alike': 'alike_def over_and twin_in twin_in_back turn_or turn_turn',
        'refilled_sub': 'refilled_def after_gives then_assoc',
        'part_sub': 'part_def good_row row_then refilled_sub',
        'twin_sub': 'twin_def part_sub turn_then subst_def place_turn then_assoc',
        'twin_some': 'twin_sub subst_def placed or_and or_turn',
        'twin_both': 'twin_alike twin_some over_and',
        'twin_same': 'twin_both exact or_assoc or_turn',
        'part_all': 'part_def good_row row_then refilled_some good_val and_or and_turn or_turn',
        'part_less': 'part_all reach_back twin_def twin_same more_then then_same or_assoc or_turn',
        'good_left': 'good_row row_then good_val at_val_def fork_part less_then then_assoc more_then or_all or_turn or_assoc and_or and_turn',
        'good_part': 'part_less part_def or_and and_turn or_turn or_assoc',
        'good_common': 'over_and good_part or_and and_turn or_turn',
        'good_solves': 'good_common good_left solutions_def less_then',
        'both_agree': 'agree refilled_one left_one',
        'good_within': 'good_solves and_or',
        'refilled_same': 'good_within both_agree and_assoc'}),
    'relations/seen': dict(constant='all', on=['relations/graphs'], about='''From what holds of a pair to a relation between its halves, and back.

seen(R)   x and y for which R holds of a pair of x and y. "R holds of p" is: p R z for some z''', defs='''
        seen        : seen(X) = then(turn(left), and(right, then(X, all)))''', goals='''
        reach_less  : or(then(X, Y), then(X, all)) = then(X, all)
        turned_and  : or(turn(and(X, Y)), turn(X)) = turn(X)
        seen_reach  : or(and(then(X, seen(Z)), Y), then(and(then(X, turn(left)), then(Y, turn(and(right, then(Z, all))))), and(right, then(Z, all)))) = then(and(then(X, turn(left)), then(Y, turn(and(right, then(Z, all))))), and(right, then(Z, all)))
        turned_reach : or(then(Y, turn(and(right, then(Z, all)))), then(Y, turn(right))) = then(Y, turn(right))
        seen_pair   : or(and(then(X, turn(left)), then(Y, turn(and(right, then(Z, all))))), fork(X, Y)) = fork(X, Y)
        seen_less   : or(then(and(then(X, turn(left)), then(Y, turn(and(right, then(Z, all))))), and(right, then(Z, all))), then(fork(X, Y), and(right, then(Z, all)))) = then(fork(X, Y), and(right, then(Z, all)))
        seen_row    : or(then(and(right, then(Z, all)), all), then(Z, all)) = then(Z, all)
        seen_first  : or(and(then(X, seen(Z)), Y), then(fork(X, Y), and(right, then(Z, all)))) = then(fork(X, Y), and(right, then(Z, all)))
        seen_firsts : or(then(and(then(X, seen(Z)), Y), all), then(then(fork(X, Y), and(right, then(Z, all))), all)) = then(then(fork(X, Y), and(right, then(Z, all))), all)
        seen_rows   : or(then(then(fork(X, Y), and(right, then(Z, all))), all), then(fork(X, Y), then(Z, all))) = then(fork(X, Y), then(Z, all))
        seen_fork   : or(then(and(then(X, seen(Z)), Y), all), then(fork(X, Y), then(Z, all))) = then(fork(X, Y), then(Z, all))''', use_for={
        'reach_less': 'more_then or_all or_turn',
        'turned_and': 'turn_or or_and or_turn',
        'seen_reach': 'modular_turned then_assoc seen_def',
        'turned_reach': 'turned_and more_then',
        'seen_pair': 'fork_def over_or turned_reach',
        'seen_less': 'seen_pair less_then',
        'seen_row': 'less_then or_and and_turn or_turn then_assoc all_all',
        'seen_first': 'seen_reach seen_less or_assoc or_turn',
        'seen_firsts': 'seen_first less_then',
        'seen_rows': 'seen_row more_then then_assoc',
        'seen_fork': 'seen_firsts seen_rows or_assoc or_turn'}),
    'terms/clue': dict(constant='same', on=['terms/filling', 'relations/seen', 'relations/repeat'], about='''The first difference between two terms: every solution of an equation solves it too.

A state is a term: a list of equations. An equation is a pair of terms.
listed  from a state to the equations in it       down   from an equation (a, b) to those between the first halves and the second halves, and to (b, a)
clue    from a state to a pair (x, v), a variable and a term, found by going down from an equation in the state
solved  holds for a state where both sides of every equation are the same
kept    s kept T: the state s(T) is solved, so s is a solution of T       evens   s evens (a, b): s(a) is s(b)
Finding the clue is a program that calls itself in the middle, but no induction over terms is needed: it only goes down.''', axioms='''
        clue_one    : only(clue) = clue
        clue_found  : or(clue, then(listed, star(down))) = then(listed, star(down))
        clue_binds  : or(clue, then(clue, and(then(bind, all), same))) = then(clue, and(then(bind, all), same))
        solved_row  : then(solved, all) = solved
        both_halves : then(left, all) = then(right, all)
        even_listed : or(then(kept, listed), evens) = evens
        even_down   : or(then(evens, down), evens) = evens''', defs='''
        solves      : solves = then(act, solved)
        level       : level = solutions(then(fork(left, then(right, left)), act), then(fork(left, then(right, right)), act))
        kept        : kept = seen(solves)
        evens       : evens = seen(level)
        ask         : ask = fork(left, then(right, clue))''', goals='''
        solves_row  : then(solves, all) = solves
        level_row   : then(level, all) = level
        even_star   : or(then(evens, star(down)), evens) = evens
        even_found  : or(then(kept, then(listed, star(down))), evens) = evens
        even_clue   : or(then(kept, clue), evens) = evens
        fork_row    : fork(and(then(Z, all), X), Y) = and(then(Z, all), fork(X, Y))
        fork_row_right : fork(X, and(then(Z, all), Y)) = and(then(Z, all), fork(X, Y))
        bound_var   : var = and(then(then(right, bind), all), then(right, left))
        bound_val   : val = and(then(then(right, bind), all), then(right, right))
        level_var   : at_var = and(then(then(right, bind), all), then(fork(left, then(right, left)), act))
        level_val   : at_val = and(then(then(right, bind), all), then(fork(left, then(right, right)), act))
        and_twice   : and(and(X, Y), and(X, Z)) = and(X, and(Y, Z))
        solutions_row : solutions(and(then(Z, all), X), and(then(Z, all), Y)) = and(then(Z, all), solutions(X, Y))
        level_good  : good = and(then(then(right, bind), all), level)
        ask_one     : only(ask) = ask
        right_there : or(right, then(left, all)) = then(left, all)
        right_in    : and(then(left, all), right) = right
        solves_there : and(then(left, all), and(right, solves)) = and(right, solves)
        solves_left : or(and(right, solves), then(left, kept)) = then(left, kept)
        solves_clue : or(and(solves, then(right, clue)), then(left, then(kept, clue))) = then(left, then(kept, clue))
        solves_even : or(and(solves, then(right, clue)), then(left, evens)) = then(left, evens)
        solves_both : or(and(solves, then(right, clue)), and(then(left, evens), then(right, clue))) = and(then(left, evens), then(right, clue))
        solves_all  : or(and(solves, then(then(right, clue), all)), then(and(then(left, evens), then(right, clue)), all)) = then(and(then(left, evens), then(right, clue)), all)
        ask_even    : or(then(and(then(left, evens), then(right, clue)), all), then(ask, level)) = then(ask, level)
        ask_level   : or(and(solves, then(then(right, clue), all)), then(ask, level)) = then(ask, level)
        fork_first  : then(fork(left, then(right, X)), right) = then(right, X)
        ask_bind    : then(ask, then(then(right, bind), all)) = then(then(right, then(clue, bind)), all)
        clue_all    : or(then(clue, all), then(then(clue, bind), all)) = then(then(clue, bind), all)
        clue_bound  : or(then(then(right, clue), all), then(ask, then(then(right, bind), all))) = then(ask, then(then(right, bind), all))
        ask_good    : then(ask, good) = and(then(ask, then(then(right, bind), all)), then(ask, level))
        clue_less   : or(and(solves, then(then(right, clue), all)), then(then(right, clue), all)) = then(then(right, clue), all)
        clue_part   : or(and(solves, then(then(right, clue), all)), then(ask, then(then(right, bind), all))) = then(ask, then(then(right, bind), all))
        clue_good   : or(and(solves, then(then(right, clue), all)), then(ask, good)) = then(ask, good)''', use_for={
        'solves_row': 'solves_def solved_row then_assoc',
        'level_row': 'level_def solutions_def then_assoc all_all',
        'even_star': 'any_in any_kept even_down',
        'even_found': 'even_listed even_star less_then then_assoc or_turn or_assoc',
        'even_clue': 'even_found clue_found more_then or_turn or_assoc',
        'fork_row': 'fork_def row_then and_assoc',
        'fork_row_right': 'fork_def row_then and_assoc and_turn',
        'bound_var': 'var_def binding_def row_then and_turn', 'bound_val': 'val_def binding_def row_then and_turn',
        'level_var': 'at_var_def bound_var fork_row_right row_then', 'level_val': 'at_val_def bound_val fork_row_right row_then',
        'and_twice': 'and_assoc and_same and_turn',
        'solutions_row': 'solutions_def and_twice row_then',
        'level_good': 'good_def level_def level_var level_val solutions_row',
        'ask_one': 'ask_def left_one right_one clue_one only_fork only_then',
        'right_there': 'both_halves reach_less then_same',
        'right_in': 'right_there and_or and_turn',
        'solves_there': 'right_in and_assoc',
        'solves_left': 'reach_back solves_there kept_def seen_def solves_row',
        'solves_clue': 'solves_left less_then then_assoc row_then solves_row and_turn',
        'solves_even': 'solves_clue even_clue more_then or_turn or_assoc',
        'solves_both': 'solves_even over_and or_and and_turn or_turn',
        'solves_all': 'solves_both less_then row_then solves_row',
        'ask_even': 'evens_def seen_fork level_row ask_def',
        'ask_level': 'solves_all ask_even or_turn or_assoc',
        'fork_first': 'fork_right both_halves then_or_right more_then or_all or_turn and_or and_turn then_assoc',
        'ask_bind': 'ask_def fork_first then_assoc',
        'clue_all': 'clue_binds less_then placed and_all then_assoc',
        'clue_bound': 'ask_bind clue_all more_then then_assoc',
        'ask_good': 'level_good ask_one over_only',
        'clue_less': 'or_and and_turn or_turn',
        'clue_part': 'clue_bound clue_less or_turn or_assoc',
        'clue_good': 'ask_good over_and clue_part ask_level'}),
    'terms/rounds': dict(constant='same', on=['terms/clue'], about='''One round of unification keeps the solutions.

A state is a list of equations, and clue finds a variable and a term in it: see terms/clue. fill puts the term for the variable in all of the
state, and round also adds the pair of the two to it, as an equation. round_keeps says: before and after a round the solutions are the same.''', axioms='''
        act_pairs   : or(then(act, all), then(left, all)) = then(left, all)
        action      : then(fork(X, then(fork(Y, Z), act)), act) = then(fork(then(fork(X, Y), after), Z), act)
        solved_more : then(fork(only(X), fork(then(only(Y), clue), only(Z))), then(act, solved)) = and(then(fork(only(X), then(only(Y), clue)), good), then(fork(only(X), only(Z)), then(act, solved)))''', defs='''
        fill        : fill = then(fork(then(clue, bind), same), act)
        round       : round = fork(clue, fill)
        next        : next = fork(left, then(right, fill))
        later       : later = fork(left, then(right, round))''', goals='''
        fork_in     : or(fork(X, then(Y, Z)), then(Y, all)) = then(Y, all)
        fork_place  : fork(and(X, then(Y, all)), then(Y, Z)) = fork(X, then(Y, Z))
        clue_bind_one : only(then(clue, bind)) = then(clue, bind)
        same_map    : only(same) = same
        clue_fork_one : only(fork(then(clue, bind), same)) = fork(then(clue, bind), same)
        fill_one    : only(fill) = fill
        round_one   : only(round) = round
        later_one   : only(later) = later
        ask_left    : then(ask, left) = and(left, then(then(right, clue), all))
        ask_refilled : then(ask, refilled) = then(fork(left, then(right, then(clue, bind))), after)
        fill_at     : then(right, fill) = then(fork(then(right, then(clue, bind)), right), act)
        next_act    : then(next, act) = then(fork(then(ask, refilled), right), act)
        ask_row     : then(then(ask, good), all) = then(ask, good)
        ask_bound   : or(then(ask, good), then(then(right, clue), all)) = then(then(right, clue), all)
        ask_filled  : and(then(ask, good), then(ask, refilled)) = and(then(ask, good), left)
        whole_less  : or(fork(left, right), same) = same
        whole_reach : or(and(then(X, all), same), then(X, turn(X))) = then(X, turn(X))
        whole_more  : or(and(then(left, all), same), fork(left, right)) = fork(left, right)
        whole_in    : or(fork(left, right), then(left, all)) = then(left, all)
        whole       : fork(left, right) = and(then(left, all), same)
        act_in      : and(then(left, all), act) = act
        whole_act   : then(fork(left, right), act) = act
        next_same   : and(then(ask, good), then(next, act)) = and(then(ask, good), act)
        next_solves : and(then(ask, good), then(next, solves)) = and(then(ask, good), solves)
        later_open  : later = fork(left, fork(then(right, clue), then(right, fill)))
        right_fill_one : only(then(right, fill)) = then(right, fill)
        later_split : then(fork(left, fork(then(right, clue), then(right, fill))), then(act, solved)) = and(then(fork(left, then(right, clue)), good), then(fork(left, then(right, fill)), then(act, solved)))
        later_solves : then(later, solves) = and(then(ask, good), then(next, solves))
        later_same  : then(later, solves) = and(solves, then(then(right, clue), all))
        later_right : then(later, right) = then(right, round)
        left_there  : or(later, then(left, turn(left))) = then(left, turn(left))
        left_back   : or(then(turn(left), then(left, turn(left))), turn(left)) = turn(left)
        later_left  : or(then(turn(left), later), turn(left)) = turn(left)
        later_clue  : or(then(right, round), then(then(right, clue), all)) = then(then(right, clue), all)
        later_kept  : then(later, and(right, solves)) = and(then(right, round), solves)
        meet_kept   : or(then(and(then(X, kept), Y), all), then(fork(X, Y), solves)) = then(fork(X, Y), solves)
        kept_open   : then(kept, round) = then(turn(left), and(solves, then(right, round)))
        kept_on     : or(then(kept, round), kept) = kept
        back_meet   : or(and(right, then(then(left, kept), turn(round))), then(and(then(left, kept), then(right, round)), turn(round))) = then(and(then(left, kept), then(right, round)), turn(round))
        back_later  : or(and(right, then(then(left, kept), turn(round))), then(later, solves)) = then(later, solves)
        back_solves : or(and(right, then(then(left, kept), turn(round))), and(right, solves)) = and(right, solves)
        back_all    : or(Z, then(turn(left), and(right, then(left, Z)))) = then(turn(left), and(right, then(left, Z)))
        kept_back   : or(then(kept, turn(round)), kept) = kept
        round_in    : or(round, inside(kept, kept)) = inside(kept, kept)
        round_in_back : or(turn(round), inside(kept, kept)) = inside(kept, kept)
        round_keeps : or(round, alike(kept)) = alike(kept)''', use_for={
        'fork_in': 'fork_part_right reach_less then_assoc or_assoc or_turn',
        'fork_place': 'fork_row fork_in and_or and_turn or_turn',
        'clue_bind_one': 'clue_one bind_one only_then',
        'same_map': 'only_def then_same same_then turn_same and_same not_not not_and or_same',
        'clue_fork_one': 'clue_bind_one same_map only_fork',
        'fill_one': 'fill_def clue_fork_one act_one only_then',
        'round_one': 'round_def clue_one fill_one only_fork',
        'later_one': 'later_def left_one right_one round_one only_fork only_then',
        'ask_left': 'ask_def fork_left',
        'ask_refilled': 'refilled_def ask_one fork_after ask_left ask_def fork_first fork_place then_assoc',
        'fill_at': 'fill_def right_one fork_after then_same then_assoc',
        'next_act': 'next_def fill_at action ask_refilled',
        'ask_row': 'good_row then_assoc',
        'ask_bound': 'ask_def fork_all',
        'ask_filled': 'over_only ask_one refilled_same ask_left ask_bound and_or and_assoc and_turn or_turn',
        'whole_less': 'fork_def pair_once',
        'whole_reach': 'reach_back then_same',
        'whole_more': 'fork_def whole_reach over_and both_halves',
        'whole_in': 'fork_part reach_less or_assoc or_turn',
        'whole': 'whole_less whole_more whole_in over_and or_turn',
        'act_in': 'act_pairs reach_less then_same or_assoc and_or and_turn or_turn',
        'whole_act': 'whole placed act_in',
        'next_same': 'next_act ask_row ask_filled fork_row row_then whole_act',
        'next_solves': 'solves_def next_same ask_row row_then then_assoc',
        'later_open': 'later_def round_def right_one fork_after',
        'right_fill_one': 'right_one fill_one only_then',
        'later_split': 'solved_more left_one right_one right_fill_one',
        'later_solves': 'later_open later_split solves_def ask_def next_def',
        'later_same': 'later_solves next_solves clue_good ask_bound over_and and_or or_and and_turn or_turn and_assoc',
        'later_right': 'later_def fork_first',
        'left_there': 'later_def fork_part',
        'left_back': 'left_one only_one less_then same_then then_assoc',
        'later_left': 'left_there left_back more_then or_assoc or_turn',
        'later_clue': 'round_def fork_part reach_less then_or_right then_assoc or_assoc or_turn',
        'later_kept': 'over_only later_one later_right later_same later_clue and_or and_assoc and_turn or_turn',
        'meet_kept': 'kept_def seen_fork solves_row',
        'kept_open': 'kept_def seen_def solves_row row_then then_assoc and_turn',
        'kept_on': 'kept_open later_kept later_left less_then then_assoc kept_def seen_def solves_row and_turn',
        'back_meet': 'modular_turned turn_turn and_turn',
        'back_later': 'back_meet meet_kept reach_less later_def or_assoc or_turn',
        'back_solves': 'back_later later_same over_and or_and and_turn or_turn or_assoc',
        'back_all': 'modular every_pair turn_turn and_all and_turn',
        'kept_back': 'back_all back_solves kept_def seen_def solves_row more_then then_assoc or_assoc or_turn',
        'round_in': 'any_into kept_on',
        'round_in_back': 'any_into kept_back',
        'round_keeps': 'alike_def over_and round_in round_in_back turn_or turn_turn'}),
    'terms/unification': dict(constant='same', on=['terms/rounds', 'relations/loops'], about='''Unification keeps the solutions, for any number of rounds.

star(round) goes from a state to any state that some rounds lead to. A substitution solves the one exactly when it solves the other.
What a round is, and what is assumed about terms, is in terms/rounds and below. When to stop is not said here.''', goals='''
        all_rounds_keep : or(star(round), alike(kept)) = alike(kept)
        all_rounds_back : or(turn(star(round)), alike(kept)) = alike(kept)
        no_solution_lost : or(then(kept, star(round)), kept) = kept
        no_solution_new : or(then(kept, turn(star(round))), kept) = kept''', use_for={
        'all_rounds_keep': 'round_keeps star_grow alike_star',
        'all_rounds_back': 'all_rounds_keep alike_turn turn_or',
        'no_solution_lost': 'more_then all_rounds_keep any_carried or_assoc or_turn',
        'no_solution_new': 'more_then all_rounds_back any_carried or_assoc or_turn'}),
    'relations/trees': dict(constant='all', on=['relations/seen', 'relations/loops'], about='''Things made of pairs: programs that do the same on both halves, and induction for them.

halves          from a pair to each of its halves
built(L, N, F)  one step of a program on trees: L gives the answer without going down, or F does both halves and N puts the two answers together
wrong(F, G)     holds of x where F gives something that G doesn't
wrong_down is the step of the induction, for any L, N, F and G: where built(L, N, F) is wrong, F is wrong on one of the halves. ground says that going
down ends: from every x that has R there is a way down to one that has R and whose halves don't. Together: nothing is wrong anywhere.''', axioms='''
        ground      : or(X, then(star(halves), and(X, not(then(halves, X))))) = then(star(halves), and(X, not(then(halves, X))))''', defs='''
        halves      : halves = or(left, right)
        built       : built(X, Y, Z) = or(X, then(fork(then(left, Z), then(right, Z)), Y))
        wrong       : wrong(X, Y) = then(and(X, not(Y)), all)
        both_ways   : both_ways(X) = fork(then(left, X), then(right, X))
        under       : under(X, Y) = then(halves, wrong(X, Y))''', goals='''
        fork_or     : fork(or(X, Y), Z) = or(fork(X, Z), fork(Y, Z))
        fork_or_right : fork(X, or(Y, Z)) = or(fork(X, Y), fork(X, Z))
        fork_there  : or(fork(X, Y), then(X, all)) = then(X, all)
        fork_there_right : or(fork(X, Y), then(Y, all)) = then(Y, all)
        fork_split_left : or(fork(or(X, Y), or(Z, W)), or(fork(X, or(Z, W)), then(Y, all))) = or(fork(X, or(Z, W)), then(Y, all))
        fork_split_right : or(fork(X, or(Z, W)), or(fork(X, Z), then(W, all))) = or(fork(X, Z), then(W, all))
        fork_split  : or(fork(or(X, Y), or(Z, W)), or(fork(X, Z), or(then(Y, all), then(W, all)))) = or(fork(X, Z), or(then(Y, all), then(W, all)))
        split       : or(Y, and(X, not(Y))) = or(X, Y)
        less_or     : or(then(Z, X), then(Z, or(X, Y))) = then(Z, or(X, Y))
        down_split  : or(then(Z, X), or(then(Z, Y), then(Z, and(X, not(Y))))) = or(then(Z, Y), then(Z, and(X, not(Y))))
        fork_more   : or(fork(X, Y), fork(or(X, Z), Y)) = fork(or(X, Z), Y)
        fork_more_right : or(fork(X, Y), fork(X, or(Y, Z))) = fork(X, or(Y, Z))
        ways_left   : or(fork(then(left, Z), Y), fork(or(then(left, W), then(left, and(Z, not(W)))), Y)) = fork(or(then(left, W), then(left, and(Z, not(W)))), Y)
        ways_right  : or(fork(X, then(right, Z)), fork(X, or(then(right, W), then(right, and(Z, not(W)))))) = fork(X, or(then(right, W), then(right, and(Z, not(W)))))
        ways_both   : or(both_ways(Z), fork(or(then(left, W), then(left, and(Z, not(W)))), or(then(right, W), then(right, and(Z, not(W)))))) = fork(or(then(left, W), then(left, and(Z, not(W)))), or(then(right, W), then(right, and(Z, not(W)))))
        under_row   : then(under(X, Y), all) = under(X, Y)
        under_open  : under(Z, W) = or(then(then(left, and(Z, not(W))), all), then(then(right, and(Z, not(W))), all))
        ways_split  : or(fork(or(then(left, W), then(left, and(Z, not(W)))), or(then(right, W), then(right, and(Z, not(W))))), or(both_ways(W), under(Z, W))) = or(both_ways(W), under(Z, W))
        ways_less   : or(both_ways(Z), or(both_ways(W), under(Z, W))) = or(both_ways(W), under(Z, W))
        under_then  : or(then(under(Z, W), Y), under(Z, W)) = under(Z, W)
        ways_then   : or(then(both_ways(Z), Y), or(then(both_ways(W), Y), then(under(Z, W), Y))) = or(then(both_ways(W), Y), then(under(Z, W), Y))
        ways_then_less : or(then(both_ways(Z), Y), or(then(both_ways(W), Y), under(Z, W))) = or(then(both_ways(W), Y), under(Z, W))
        built_open  : built(X, Y, Z) = or(X, then(both_ways(Z), Y))
        built_less  : or(built(X, Y, Z), or(built(X, Y, W), under(Z, W))) = or(built(X, Y, W), under(Z, W))
        rest_less   : or(and(or(Y, Z), not(Y)), Z) = Z
        apart_less  : or(and(X, Z), and(or(X, Y), Z)) = and(or(X, Y), Z)
        built_apart : or(and(built(X, Y, Z), not(built(X, Y, W))), and(or(built(X, Y, W), under(Z, W)), not(built(X, Y, W)))) = and(or(built(X, Y, W), under(Z, W)), not(built(X, Y, W)))
        built_wrong : or(and(built(X, Y, Z), not(built(X, Y, W))), under(Z, W)) = under(Z, W)
        wrong_down  : or(wrong(built(X, Y, Z), built(X, Y, W)), then(halves, wrong(Z, W))) = then(halves, wrong(Z, W))''', use_for={
        'fork_or': 'fork_def then_or over_or and_turn', 'fork_or_right': 'fork_def then_or over_or',
        'fork_there': 'fork_part reach_less or_assoc or_turn', 'fork_there_right': 'fork_part_right reach_less or_assoc or_turn',
        'fork_split_left': 'fork_or fork_there or_assoc or_turn or_same',
        'fork_split_right': 'fork_or_right fork_there_right or_assoc or_turn or_same',
        'fork_split': 'fork_split_left fork_split_right or_assoc or_turn',
        'split': 'over_and excluded and_all and_turn or_turn',
        'less_or': 'more_then',
        'down_split': 'then_or_right split less_or or_turn',
        'fork_more': 'fork_or or_assoc or_same', 'fork_more_right': 'fork_or_right or_assoc or_same',
        'ways_left': 'down_split fork_more or_turn', 'ways_right': 'down_split fork_more_right or_turn',
        'ways_both': 'both_ways_def ways_left ways_right or_assoc or_turn',
        'under_row': 'under_def wrong_def then_assoc all_all',
        'under_open': 'under_def wrong_def halves_def then_or then_assoc',
        'ways_split': 'fork_split both_ways_def under_open',
        'ways_less': 'ways_both ways_split or_assoc or_turn',
        'under_then': 'under_row reach_less',
        'ways_then': 'ways_less then_or',
        'ways_then_less': 'ways_then under_then or_assoc or_turn',
        'built_open': 'built_def both_ways_def',
        'built_less': 'built_open ways_then_less or_assoc or_turn or_same',
        'rest_less': 'over_or excluded or_none or_and and_turn or_turn not_not not_and or_not',
        'apart_less': 'over_or and_turn or_assoc or_same',
        'built_apart': 'built_less apart_less or_turn',
        'built_wrong': 'built_apart rest_less or_assoc or_turn',
        'wrong_down': 'built_wrong wrong_def less_then under_row under_def'}),
    'relations/tree_induction': dict(constant='same', on=['relations/trees'], about='''Induction for programs that call themselves in the middle, on both halves of a pair.

go     what the program computes: it is one step of itself, with leaf for where it stops and node for putting the two answers together
claim  any relation. If claim holds of one step, given that it holds of the two halves, then it holds of all that the program gives
"claim holds of F" is: F is part of claim.''', axioms='''
        go_open     : go = built(leaf, node, go)
        claim_step  : or(built(leaf, node, claim), claim) = claim''', goals='''
        wrong_less  : or(wrong(X, or(Y, Z)), wrong(X, Y)) = wrong(X, Y)
        nothing_left : and(X, not(or(X, Y))) = not(all)
        go_step     : or(wrong(go, claim), wrong(built(leaf, node, go), built(leaf, node, claim))) = wrong(built(leaf, node, go), built(leaf, node, claim))
        go_down     : or(wrong(go, claim), then(halves, wrong(go, claim))) = then(halves, wrong(go, claim))
        go_lowest   : and(wrong(go, claim), not(then(halves, wrong(go, claim)))) = not(all)
        never_wrong : wrong(go, claim) = not(all)
        never_apart : and(go, not(claim)) = not(all)
        tree_induction : or(go, claim) = claim''', use_for={
        'wrong_less': 'wrong_def not_or over_and and_assoc and_turn or_and or_turn less_then',
        'nothing_left': 'not_or and_assoc excluded not_and not_not and_turn or_turn and_all or_all or_none',
        'go_step': 'wrong_less claim_step go_open or_turn',
        'go_down': 'go_step wrong_down or_assoc or_turn',
        'go_lowest': 'go_down nothing_left',
        'never_wrong': 'ground go_lowest then_none or_none',
        'never_apart': 'never_wrong wrong_def reach_less then_same or_none or_turn',
        'tree_induction': 'never_apart split or_none or_turn'}),
    'sets/russell': dict(constant='same', on=['relations/diagonal'], use='diagonal', about='''Russell's paradox, as a theorem: no set has as its members exactly the sets that are not members of themselves.

Set theory without variables, after Tarski and Givant (1987): a wire is a relation between sets, and the only new box is member. Nothing is
assumed about it, so this is one case of relations/diagonal. "The barber who shaves those who don't shave themselves" is another.''', goals='''
        russell : then(all, differ(member, outside(member))) = all'''),
    'sets/extensionality': dict(constant='same', on=['relations/single'], about='''The first axiom about "x is a member of y": sets with the same members are the same set.

alike(member) is "has the same members", from relations/inside.
empty    x empty y: y has no members, and x is any set       single   x single y: x is the only member of y''', axioms='''
        extensionality : or(alike(member), same) = same''', defs='''
        empty    : empty = not(then(all, member))
        single   : single = turn(only(turn(member)))''', goals='''
        same_members : alike(member) = same
        subsets      : and(inside(member, member), turn(inside(member, member))) = same
        empty_part   : or(then(turn(empty), empty), turn(empty)) = turn(empty)
        empty_inside : or(then(turn(empty), empty), inside(member, member)) = inside(member, member)
        empty_turn   : turn(then(turn(empty), empty)) = then(turn(empty), empty)
        empty_once   : or(then(turn(empty), empty), same) = same
        single_reach : or(then(member, then(turn(single), single)), member) = member
        single_inside : or(then(turn(single), single), inside(member, member)) = inside(member, member)
        single_turn  : turn(then(turn(single), single)) = then(turn(single), single)
        single_once  : or(then(turn(single), single), same) = same''', use_for={
        'same_members': 'or_turn alike_self extensionality',
        'subsets': 'same_members alike_def',
        'empty_part': 'empty_def then_not_all or_turn or_all then_or_right turn_not turn_then turn_all turn_turn',
        'empty_inside': 'or_turn or_assoc empty_part inside_none empty_def',
        'empty_turn': 'turn_then turn_turn',
        'empty_once': 'turn_or over_and empty_inside empty_turn subsets',
        'single_reach': 'single_def turn_turn then_assoc only_match only_part then_or then_or_right same_then or_turn or_assoc turn_or or_same',
        'single_inside': 'or_turn or_assoc or_same inside_make inside_grow single_reach',
        'single_turn': 'turn_then turn_turn',
        'single_once': 'turn_or over_and single_inside single_turn subsets'}),
    'sets/processes': dict(constant='same', on=['relations/inside'], about='''Sets that are not known by their members, and the equality that makes them so (Turchin, 1987).

For Turchin a set is a process that lets things out, and two processes can let out the same. So he defines when two sets are equal:
what comes out of one is equal to something that comes out of the other. That calls itself, and it makes sense because the sets are regular.

comes    x comes y: x comes out of y                equals    x equals y: x and y are equal sets
belongs  x belongs y: x is equal to something that comes out of y. This is his "is a member of"
included x included y: all that comes out of x belongs to y

belongs_known is the axiom of sets/extensionality, for belongs in place of member and equals in place of same. There it is assumed. Here it follows.
nearly, doubt and calm are only for the proof: nearly is what should be equals, doubt x where it isn't, calm x if there is no doubt about what comes out of x.''', defs='''
        belongs  : belongs = then(equals, comes)
        included : included = inside(comes, belongs)
        nearly     : nearly = or(same, then(equals, equals))
        doubt    : doubt = then(and(nearly, not(equals)), all)
        calm     : calm = inside(comes, not(doubt))''', axioms='''
        equals_open : equals = and(included, turn(included))
        regular    : or(X, then(all, and(X, not(then(turn(comes), X))))) = then(all, and(X, not(then(turn(comes), X))))''', goals='''
        equals_turn   : turn(equals) = equals
        equals_part   : or(equals, included) = included
        equals_moves  : or(then(comes, equals), belongs) = belongs
        nearly_turn    : turn(nearly) = nearly
        nearly_two     : or(then(comes, then(equals, equals)), then(equals, belongs)) = then(equals, belongs)
        nearly_moves   : or(then(comes, nearly), then(nearly, comes)) = then(nearly, comes)
        cut_off          : and(X, or(and(X, Y), and(not(X), Z))) = and(X, Y)
        cut_right    : or(and(X, Y), and(X, not(Y))) = X
        cut_left     : or(and(X, Y), and(not(X), Y)) = Y
        and_less     : or(and(X, Z), and(or(X, Y), Z)) = and(or(X, Y), Z)
        rows_reach   : or(X, then(X, all)) = then(X, all)
        rows_part    : or(then(and(then(X, all), Y), Z), then(X, all)) = then(X, all)
        rows_part_not : or(then(and(not(then(X, all)), Y), Z), not(then(X, all))) = not(then(X, all))
        rows_split   : or(then(and(then(X, all), Y), Z), then(and(not(then(X, all)), Y), Z)) = then(Y, Z)
        rows_kept    : and(then(X, all), then(and(then(X, all), Y), Z)) = then(and(then(X, all), Y), Z)
        rows_kept_not : and(not(then(X, all)), then(and(not(then(X, all)), Y), Z)) = then(and(not(then(X, all)), Y), Z)
        rows         : and(then(X, all), then(Y, Z)) = then(and(then(X, all), Y), Z)
        rows_not     : and(not(then(X, all)), then(Y, Z)) = then(and(not(then(X, all)), Y), Z)
        rows_apart   : then(turn(then(Y, all)), not(then(Y, all))) = not(all)
        rows_apart_too : then(turn(not(then(Y, all))), then(Y, all)) = not(all)
        rows_middle  : then(and(X, turn(then(Y, all))), and(not(then(Y, all)), Z)) = not(all)
        rows_middle_too : then(and(X, turn(not(then(Y, all)))), and(then(Y, all), Z)) = not(all)
        rows_left    : then(X, and(not(then(Y, all)), Z)) = then(and(X, turn(not(then(Y, all)))), and(not(then(Y, all)), Z))
        rows_right   : then(and(X, turn(not(then(Y, all)))), Z) = then(and(X, turn(not(then(Y, all)))), and(not(then(Y, all)), Z))
        rows_turned  : then(X, and(not(then(Y, all)), Z)) = then(and(X, turn(not(then(Y, all)))), Z)
        no_doubt     : or(and(not(doubt), nearly), equals) = equals
        no_doubt_turned : or(and(nearly, turn(not(doubt))), equals) = equals
        calm_rows    : then(calm, all) = calm
        calm_use     : or(then(comes, calm), not(doubt)) = not(doubt)
        calm_out_calm : or(then(comes, and(calm, nearly)), not(doubt)) = not(doubt)
        calm_out_nearly : or(then(comes, and(calm, nearly)), then(nearly, comes)) = then(nearly, comes)
        calm_out_equals : or(and(not(doubt), then(nearly, comes)), belongs) = belongs
        calm_out     : or(then(comes, and(calm, nearly)), belongs) = belongs
        calm_out_part : or(and(calm, nearly), included) = included
        calm_down    : or(and(comes, turn(calm)), not(doubt)) = not(doubt)
        calm_columns : and(then(X, Y), turn(calm)) = then(X, and(Y, turn(calm)))
        calm_back_is : then(comes, and(turn(calm), nearly)) = and(then(comes, nearly), turn(calm))
        calm_back_moves : or(then(comes, and(turn(calm), nearly)), then(nearly, and(comes, turn(calm)))) = then(nearly, and(comes, turn(calm)))
        calm_down_both : or(and(comes, turn(calm)), and(not(doubt), comes)) = and(not(doubt), comes)
        calm_back_down : or(then(nearly, and(comes, turn(calm))), then(nearly, and(not(doubt), comes))) = then(nearly, and(not(doubt), comes))
        calm_back_equals : or(then(nearly, and(not(doubt), comes)), belongs) = belongs
        calm_back    : or(then(comes, and(turn(calm), nearly)), belongs) = belongs
        calm_back_in : or(and(turn(calm), nearly), included) = included
        calm_back_part : or(and(calm, nearly), turn(included)) = turn(included)
        calm_equals   : or(and(calm, nearly), equals) = equals
        doubt_less   : or(doubt, not(calm)) = not(calm)
        calm_not     : not(calm) = then(turn(comes), doubt)
        doubt_calm   : and(calm, doubt) = not(all)
        doubt_lowest : and(doubt, not(then(turn(comes), doubt))) = not(all)
        doubt_none   : doubt = not(all)
        nearly_equals   : or(nearly, equals) = equals
        equals_same   : or(same, equals) = equals
        equals_two    : then(equals, equals) = equals
        belongs_left : then(equals, belongs) = belongs
        belongs_right : then(belongs, equals) = belongs
        comes_belongs : or(comes, belongs) = belongs
        included_use  : or(then(belongs, included), belongs) = belongs
        included_less : or(inside(belongs, belongs), included) = included
        included_more : or(included, inside(belongs, belongs)) = inside(belongs, belongs)
        included_same : inside(belongs, belongs) = included
        belongs_known : alike(belongs) = equals''', use_for={
        'doubt_calm': 'and_or and_same and_turn cut_off differ_def doubt_less excluded not_and not_not or_none over_differ',
        'calm_down': 'and_all and_turn calm_rows calm_use not_not or_assoc or_turn rows_reach rows_turned then_not_all',
        'calm_not': 'calm_def inside_def not_not',
        'doubt_lowest': 'calm_not doubt_calm not_not and_turn',
        'included_same': 'included_less included_more or_turn',
        'included_more': 'included_use inside_make inside_grow or_assoc or_turn',
        'included_less': 'comes_belongs inside_less included_def and_or and_turn or_turn',
        'included_use': 'inside_use included_def belongs_def belongs_left then_assoc more_then',
        'comes_belongs': 'belongs_def equals_same then_or same_then',
        'belongs_right': 'equals_moves belongs_def then_assoc equals_two more_then equals_same then_or_right then_same or_assoc or_turn',
        'equals_two': 'nearly_equals nearly_def equals_same less_then same_then or_assoc or_turn or_same',
        'doubt_none': 'regular doubt_lowest then_none or_none',
        'doubt_less': 'calm_equals doubt_def calm_rows then_not_all less_then not_and not_not not_or excluded and_turn or_turn over_or or_and and_or and_all or_none',
        'calm_equals': 'calm_out_part calm_back_part equals_open over_and or_turn',
        'calm_columns': 'calm_rows rows turn_then turn_and turn_turn turn_all and_turn',
        'rows_reach': 'then_or_right or_all then_same or_turn',
        'calm_back_down': 'calm_down_both more_then',
        'calm_down_both': 'calm_down over_and or_and and_turn or_turn and_or',
        'calm_back_moves': 'calm_back_is calm_columns nearly_moves and_less',
        'calm_back_is': 'calm_columns and_turn',
        'rows_right': 'cut_left then_or_right rows_middle_too or_none or_turn',
        'rows_left': 'cut_right then_or turn_not rows_middle or_none or_turn',
        'rows': 'rows_split rows_kept rows_kept_not cut_off',
        'rows_kept_not': 'rows_part_not and_or and_turn or_turn',
        'rows_kept': 'rows_part and_or and_turn or_turn',
        'and_less': 'over_or and_turn or_assoc or_same or_turn',
        'cut_left': 'cut_right and_turn',
        'cut_right': 'over_or excluded and_all and_turn or_turn',
        'cut_off': 'and_or and_assoc and_same and_turn excluded not_or not_and not_not or_none and_all or_turn over_or or_and',
        'rows_part': 'then_part and_turn and_assoc then_or rows_reach or_and and_or then_assoc all_all or_turn less_then more_then or_all',
        'rows_part_not': 'rows_part then_not_all then_assoc',
        'rows_split': 'then_or over_or excluded and_turn and_all or_turn',
        'rows_not': 'rows then_not_all',
        'rows_apart': 'then_left then_assoc turn_then turn_all all_all turn_not or_none or_turn turn_turn then_not_all then_none rows_reach none_then',
        'rows_apart_too': 'rows_apart turn_then turn_turn turn_not turn_all',
        'rows_middle': 'rows_apart less_then more_then or_and and_turn or_turn or_none then_none',
        'rows_middle_too': 'rows_apart_too less_then more_then or_and and_turn or_turn or_none then_none',
        'rows_turned': 'rows_left rows_right',
        'calm_out_calm': 'calm_use more_then or_and and_turn or_turn or_assoc',
        'calm_out_nearly': 'nearly_moves more_then or_and and_turn or_turn or_assoc',
        'calm_out_equals': 'rows_not doubt_def no_doubt less_then belongs_def',
        'calm_out': 'calm_out_calm calm_out_nearly calm_out_equals over_and or_turn or_assoc and_same',
        'calm_out_part': 'calm_out inside_make inside_grow included_def or_assoc or_turn',
        'calm_back_equals': 'rows_turned doubt_def no_doubt_turned less_then belongs_def',
        'calm_back': 'calm_back_moves calm_back_down calm_back_equals or_assoc or_turn',
        'calm_back_in': 'calm_back inside_make inside_grow included_def or_assoc or_turn',
        'calm_back_part': 'calm_back_in turn_or turn_and turn_turn nearly_turn',
        'equals_turn': 'equals_open turn_and turn_turn and_turn',
        'equals_part': 'equals_open and_turn or_and or_turn',
        'equals_moves': 'equals_part included_def inside_use more_then or_assoc or_turn',
        'nearly_turn': 'nearly_def turn_or turn_same turn_then equals_turn',
        'nearly_two': 'belongs_def equals_moves less_then more_then then_assoc or_assoc or_turn',
        'nearly_moves': 'nearly_def nearly_two belongs_def then_or then_or_right then_same same_then then_assoc or_assoc or_turn or_same',
        'no_doubt': 'doubt_def not_or not_and not_not and_or over_or and_turn or_turn or_and rows_reach excluded and_all or_none and_assoc or_assoc',
        'no_doubt_turned': 'no_doubt nearly_turn equals_turn turn_or turn_and turn_turn and_turn',
        'calm_rows': 'calm_def doubt_def inside_def not_not then_assoc then_not_all all_all',
        'calm_use': 'calm_def inside_use',
        'nearly_equals': 'doubt_none no_doubt not_not and_all and_turn',
        'equals_same': 'nearly_equals nearly_def or_assoc or_turn or_same',
        'belongs_left': 'belongs_def then_assoc equals_two',
        'belongs_known': 'alike_def included_same equals_open'}),
    'sets/programs': dict(constant='same', on=['sets/processes', 'programs/yields'], about='''The axioms of the empty set, of pairs and of union, for programs that are sets (Turchin, 1987, section 5).

A program is the set of what it lets out (programs/yields). It is solid if going down from it, to something that it lets out and so on, always ends.
Turchin calls that regular. A program that isn't solid counts as a set without elements: that is what comes_solid says, and it joins the two theories.
solid_open says that x is solid exactly when all that x lets out is solid. solid_down is induction: among the solid x that have X there is a lowest one.
x solid y doesn't depend on y. fine is for a pair: both halves are solid.
regular_here is the axiom regular of sets/processes. With solid it is a theorem, so it adds nothing to what is on trust.''', defs='''
        fine       : fine = not(then(or(left, right), not(solid)))''', axioms='''
        solid_flat  : then(solid, all) = solid
        solid_open  : inside(turn(yields), solid) = solid
        solid_down  : or(and(solid, X), then(all, and(and(solid, X), not(then(yields, X))))) = then(all, and(and(solid, X), not(then(yields, X))))
        comes_solid : turn(comes) = and(solid, yields)''', goals='''
        no_both          : and(X, not(X)) = not(all)
        and_none         : and(X, not(all)) = not(all)
        drop_first       : and(or(X, Y), not(X)) = and(Y, not(X))
        map_two          : or(then(only(X), Y), then(only(X), not(Y))) = then(only(X), all)
        map_apart        : and(then(only(X), Y), then(only(X), not(Y))) = not(all)
        map_keep         : and(then(only(X), not(Y)), not(then(only(X), Y))) = then(only(X), not(Y))
        map_not          : then(only(X), not(Y)) = and(then(only(X), all), not(then(only(X), Y)))
        solid_is         : not(then(yields, not(solid))) = solid
        solid_not        : then(yields, not(solid)) = not(solid)
        two_of_not       : then(two_of, not(Y)) = not(then(two_of, Y))
        union_of_not     : then(union_of, not(Y)) = not(then(union_of, Y))
        silent_not       : then(silent, not(Y)) = not(then(silent, Y))
        two_fine         : then(two_of, solid) = fine
        union_solid      : then(union_of, solid) = solid
        silent_solid     : then(silent, solid) = all
        down_belongs     : turn(belongs) = then(turn(comes), equals)
        silent_comes     : then(silent, turn(comes)) = not(all)
        no_members       : then(silent, turn(belongs)) = not(all)
        two_comes        : then(two_of, turn(comes)) = and(fine, or(left, right))
        union_comes      : then(union_of, turn(comes)) = and(solid, then(yields, yields))
        not_solid_flat   : then(not(solid), all) = not(solid)
        fine_flat        : then(then(or(left, right), not(solid)), all) = then(or(left, right), not(solid))
        fine_rows        : and(fine, then(Y, Z)) = then(and(fine, Y), Z)
        two_members      : then(two_of, turn(belongs)) = and(fine, then(or(left, right), equals))
        solid_rows       : and(solid, then(Y, Z)) = then(and(solid, Y), Z)
        solid_pass       : or(then(turn(yields), solid), solid) = solid
        solid_middle     : then(X, solid) = then(and(X, turn(solid)), all)
        solid_pass_all   : or(and(turn(yields), turn(solid)), solid) = solid
        solid_pass_turned : or(and(yields, solid), turn(solid)) = turn(solid)
        solid_stays      : and(and(solid, yields), turn(solid)) = and(solid, yields)
        solid_moves      : then(X, and(solid, Z)) = then(and(X, turn(solid)), Z)
        down_twice       : then(turn(comes), turn(comes)) = and(solid, then(yields, yields))
        equals_members   : then(equals, turn(belongs)) = turn(belongs)
        union_members    : then(union_of, turn(belongs)) = then(turn(belongs), turn(belongs))
        down_solid          : or(then(turn(comes), X), solid) = solid
        down_less        : or(then(turn(comes), X), then(yields, X)) = then(yields, X)
        not_less         : or(not(or(X, Y)), not(X)) = not(X)
        down_out         : or(not(solid), not(then(turn(comes), X))) = not(then(turn(comes), X))
        down_not         : or(not(then(yields, X)), not(then(turn(comes), X))) = not(then(turn(comes), X))
        and_grow         : or(and(X, Y), and(X, or(Y, Z))) = and(X, or(Y, Z))
        low_out          : or(and(X, not(solid)), and(X, not(then(turn(comes), X)))) = and(X, not(then(turn(comes), X)))
        low_in           : or(and(X, not(then(yields, X))), and(X, not(then(turn(comes), X)))) = and(X, not(then(turn(comes), X)))
        low_drop         : or(and(and(Y, X), Z), and(X, Z)) = and(X, Z)
        low_solid        : or(and(and(solid, X), not(then(yields, X))), and(X, not(then(turn(comes), X)))) = and(X, not(then(turn(comes), X)))
        low_solid_all    : or(then(all, and(and(solid, X), not(then(yields, X)))), then(all, and(X, not(then(turn(comes), X))))) = then(all, and(X, not(then(turn(comes), X))))
        solid_low        : or(and(solid, X), then(all, and(X, not(then(turn(comes), X))))) = then(all, and(X, not(then(turn(comes), X))))
        low_all           : or(X, then(all, X)) = then(all, X)
        other_low        : or(and(X, not(solid)), then(all, and(X, not(then(turn(comes), X))))) = then(all, and(X, not(then(turn(comes), X))))
        regular_here     : or(X, then(all, and(X, not(then(turn(comes), X))))) = then(all, and(X, not(then(turn(comes), X))))''', use_for={
        'no_both': 'excluded not_or not_not and_turn',
        'and_none': 'not_and not_not or_all',
        'drop_first': 'over_or and_turn no_both or_none or_turn',
        'map_two': 'then_or_right excluded',
        'map_apart': 'over_only no_both then_none',
        'map_keep': 'map_apart cut_right and_turn or_none or_turn',
        'map_not': 'map_two map_keep drop_first',
        'solid_is': 'solid_open inside_def turn_turn',
        'solid_not': 'solid_is not_not',
        'two_of_not': 'map_not two_of_one two_of_some and_all and_turn',
        'union_of_not': 'map_not union_of_one union_of_some and_all and_turn',
        'silent_not': 'map_not silent_one silent_some and_all and_turn',
        'two_fine': 'solid_is two_of_not two_yields then_assoc fine_def',
        'union_solid': 'solid_is solid_not union_of_not union_yields then_assoc not_not',
        'silent_solid': 'solid_is silent_not silent_yields then_assoc none_then not_not',
        'down_belongs': 'belongs_def turn_then equals_turn',
        'silent_comes': 'comes_solid over_only silent_one silent_yields and_none',
        'no_members': 'down_belongs silent_comes then_assoc none_then',
        'two_comes': 'comes_solid over_only two_of_one two_fine two_yields',
        'union_comes': 'comes_solid over_only union_of_one union_solid union_yields',
        'not_solid_flat': 'solid_flat then_not_all',
        'fine_flat': 'not_solid_flat then_assoc',
        'fine_rows': 'fine_def fine_flat rows_not',
        'two_members': 'down_belongs then_assoc two_comes fine_rows',
        'solid_rows': 'solid_flat rows',
        'solid_pass': 'solid_open inside_use',
        'solid_middle': 'middle solid_flat and_all',
        'solid_pass_all': 'solid_pass solid_middle all_reach or_assoc or_turn',
        'solid_pass_turned': 'solid_pass_all turn_or turn_and turn_turn',
        'solid_stays': 'solid_pass_turned and_or and_turn',
        'solid_moves': 'middle solid_flat',
        'down_twice': 'comes_solid solid_moves solid_stays solid_rows',
        'equals_members': 'belongs_right turn_then equals_turn',
        'union_members': 'down_belongs equals_members then_assoc union_comes down_twice',
        'down_solid': 'comes_solid solid_rows or_and or_turn and_turn',
        'down_less': 'comes_solid less_then or_and or_turn and_turn',
        'not_less': 'not_or or_and or_turn',
        'down_out': 'down_solid not_less',
        'down_not': 'down_less not_less',
        'and_grow': 'over_or or_assoc or_same',
        'low_out': 'down_out and_grow',
        'low_in': 'down_not and_grow',
        'low_drop': 'or_and or_turn and_turn and_assoc',
        'low_solid': 'low_in low_drop or_assoc',
        'low_solid_all': 'low_solid more_then',
        'solid_low': 'solid_down low_solid_all or_assoc or_turn',
        'low_all': 'then_or same_then or_all or_turn',
        'other_low': 'low_out low_all or_assoc or_turn',
        'regular_here': 'solid_low other_low cut_right or_assoc or_turn and_turn'}),
    'sets/pairs': dict(constant='same', on=['sets/extensionality'], about='''The axiom of pairs, for ordered pairs: for all sets x and y there is a set p with x as its first and y as its second.

Nothing new is needed to say it. Kuratowski's pair of x and y is the set with two members {x} and {x, y}. So, of a set p,
  first    is the x with {x} in p, if there is one such x
  second   is the member of a member of p that is not the first, if there is one such; if there is none, it is the first''', defs='''
        first    : first = only(turn(then(single, member)))
        second   : second = other(only(and(turn(then(member, member)), not(first))), first)''', axioms='''
        pairs : then(turn(first), second) = all''', goals='''
        first_one     : or(then(turn(first), first), same) = same
        second_one    : or(then(turn(second), second), same) = same
        every_first   : then(turn(first), all) = all
        every_second  : then(turn(second), all) = all''', use_for={
        'first_one': 'first_def only_one', 'second_one': 'second_def first_def other_one',
        'every_first': 'pairs or_turn or_all then_or_right', 'every_second': 'pairs or_turn or_all then_or_right turn_then turn_turn turn_all'}),
}
# ------------------------------------------------------------ Curry, Howard and Lambek: terms and arrows are the same theory
TERM_LAWS = '''
        {n}here_on    : {p}put({p}here, {p}on(T, S)) = T
        {n}up_on      : {p}both({p}up, {p}on(T, S)) = S
        {n}put_keep   : {p}put(T, {p}keep) = T
        {n}put_put    : {p}put({p}put(T, S), R) = {p}put(T, {p}both(S, R))
        {n}keep_both  : {p}both({p}keep, S) = S
        {n}both_keep  : {p}both(S, {p}keep) = S
        {n}both_assoc : {p}both({p}both(S, R), Q) = {p}both(S, {p}both(R, Q))
        {n}both_on    : {p}both({p}on(T, S), R) = {p}on({p}put(T, R), {p}both(S, R))
        {n}on_all     : {p}on({p}put({p}here, S), {p}both({p}up, S)) = S
        {n}put_call   : {p}put({p}call(T, U), S) = {p}call({p}put(T, S), {p}put(U, S))
        {n}put_lam    : {p}put({p}lam(T), S) = {p}lam({p}put(T, {p}on({p}here, {p}both(S, {p}up))))
        {n}put_two    : {p}put({p}two(T, U), S) = {p}two({p}put(T, S), {p}put(U, S))
        {n}put_one    : {p}put({p}one(T), S) = {p}one({p}put(T, S))
        {n}put_other  : {p}put({p}other(T), S) = {p}other({p}put(T, S))
        {n}one_two    : {p}one({p}two(T, U)) = T
        {n}other_two  : {p}other({p}two(T, U)) = U
        {n}two_all    : {p}two({p}one(T), {p}other(T)) = T
        {n}beta       : {p}call({p}lam(T), U) = {p}put(T, {p}on(U, {p}keep))
        {n}eta        : {p}lam({p}call({p}put(T, {p}up), {p}here)) = T'''
ARROW_LAWS = '''
        {n}then_assoc  : {p}then({p}then(X, Y), Z) = {p}then(X, {p}then(Y, Z))
        {n}stay_then   : {p}then({p}stay, X) = X
        {n}then_stay   : {p}then(X, {p}stay) = X
        {n}pair_first  : {p}then({p}pair(X, Y), {p}first) = X
        {n}pair_second : {p}then({p}pair(X, Y), {p}second) = Y
        {n}pair_only   : {p}pair({p}then(X, {p}first), {p}then(X, {p}second)) = X
        {n}curry_apply : {p}then({p}pair({p}then({p}first, {p}curry(X)), {p}second), {p}apply) = X
        {n}curry_only  : {p}curry({p}then({p}pair({p}then({p}first, X), {p}second), {p}apply)) = X'''
laws = lambda text, n='', p='': text.format(n=n, p=p)
CASES.update({
    'categories/arrows': dict(constant='stay', about='''Arrows with products and functions: the equations of a cartesian closed category (Lambek).

  then(f, g)    f, and g after it        stay     the arrow that does nothing
  pair(f, g)    f and g side by side     first, second   the two halves
  curry(f)      f, waiting for its second input          apply    a function and its input

curry_apply and curry_only say that curry is a bijection: each arrow from A x B to C is exactly one arrow from A to the functions
from B to C. Types are left out: an equation holds for all arrows, so for those with types too. (Lambek and Scott call this a C-monoid.)
There is no unit type: "every arrow to the unit is the same one" needs types.''', axioms=laws(ARROW_LAWS), goals='''
        then_pair     : then(Z, pair(X, Y)) = pair(then(Z, X), then(Z, Y))
        pair_stay     : pair(first, second) = stay
        beta_arrows   : then(pair(curry(X), Y), apply) = then(pair(stay, Y), X)
        beta_after    : then(pair(then(Z, curry(X)), Y), apply) = then(pair(Z, Y), X)
        then_curry    : then(Z, curry(X)) = curry(then(pair(then(first, Z), second), X))
        curry_apply_only : curry(apply) = stay'''),
    'categories/terms': dict(constant='here', about='''Lambda terms up to beta and eta. Variables are counted: `here` is the nearest one, put(here, up) the next.

  call(t, u)   lam(t)   two(t, u)   one(t)   other(t)      application, function, pair, its halves
  put(t, s)    t with s in place of its variables          on(t, s)     t for the nearest variable, s for the others
  keep         every variable stays                        up           every variable counts one more
  both(s, r)   first s, then r

The put_ laws are the clauses that compute a substitution (Abadi, Cardelli, Curien and Levy, 1991), beta and eta are the last two.
Types are left out here too.''', axioms=laws(TERM_LAWS), goals='''
        put_deep    : put(T, on(put(here, S), both(up, S))) = put(T, S)
        up_all      : on(here, up) = keep
        beta_put    : put(call(lam(T), U), S) = put(T, on(put(U, S), S))
        beta_in     : call(put(lam(T), S), U) = put(T, on(U, S))
        eta_put     : lam(call(put(T, both(S, up)), here)) = put(T, S)
        up_twice    : both(both(up, up), on(U, on(T, S))) = S
        on_halves   : put(X, on(two(one(T), other(T)), S)) = put(X, on(T, S))'''),
})
CASES.update({
    'categories/terms_are_arrows': dict(constant='stay', on=['categories/arrows'], about='''Every law of terms holds for arrows. A term is an arrow from the values of its variables to its value.

The dictionary is in the definitions: putting values in a term is `then`, a function is `curry`, a call is `apply`. The names of terms have
m_ in front here (for meaning). m_beta and m_eta: beta and eta keep the arrow.''', defs='''
        m_here  : m_here = second
        m_up    : m_up = first
        m_keep  : m_keep = stay
        m_put   : m_put(T, S) = then(S, T)
        m_both  : m_both(S, R) = then(R, S)
        m_on    : m_on(T, S) = pair(S, T)
        m_call  : m_call(T, U) = then(pair(T, U), apply)
        m_lam   : m_lam(T) = curry(T)
        m_two   : m_two(T, U) = pair(T, U)
        m_one   : m_one(T) = then(T, first)
        m_other : m_other(T) = then(T, second)''', goals=laws(TERM_LAWS, 'm_', 'm_')),
    'categories/arrows_are_terms': dict(constant='here', on=['categories/terms'], about='''Every law of arrows holds for terms. An arrow is a term, and its input is the nearest variable.

The names of arrows have t_ in front here (for term). The other variables of the term are left alone: they are parameters.''', defs='''
        t_stay   : t_stay = here
        t_then   : t_then(X, Y) = put(Y, on(X, up))
        t_pair   : t_pair(X, Y) = two(X, Y)
        t_first  : t_first = one(here)
        t_second : t_second = other(here)
        t_apply  : t_apply = call(one(here), other(here))
        t_curry  : t_curry(X) = lam(put(X, on(two(put(here, up), here), both(up, up))))''', goals='''
        t_open      : both(on(two(put(here, up), here), both(up, up)), on(U, on(T, S))) = on(two(T, U), S)
        t_curry_put : call(put(t_curry(X), on(T, S)), U) = put(X, on(two(T, U), S))
        t_body      : t_then(t_pair(t_then(t_first, X), t_second), t_apply) = call(put(X, on(one(here), up)), other(here))
        t_under     : on(put(here, up), both(up, up)) = up
''' + laws(ARROW_LAWS, 't_', 't_').lstrip(), use_for={
        't_curry_put': 't_curry_def beta_in put_put t_open',
        't_curry_apply': 't_then_def t_pair_def t_first_def t_second_def t_apply_def t_curry_put put_call put_one put_other here_on one_two other_two two_all on_all up_all keep_both put_keep on_halves',
        't_open': 'both_on put_two put_put up_on here_on up_twice',
        't_body': 't_then_def t_pair_def t_first_def t_second_def t_apply_def put_call put_one put_other here_on one_two other_two',
        't_under': 'on_all put_deep up_all both_on keep_both',
        't_curry_only': 't_body t_curry_def t_under put_call put_one put_other put_put both_on here_on up_on one_two other_two eta'}),
})
CASES.update({
    'categories/there_and_back_arrows': dict(constant='stay', on=['categories/terms_are_arrows'], about='''From arrows to terms and back to arrows: nothing is lost.

An arrow f comes back as into(f), which is f with parameters in front that it does not look at. The theorems say that this goes through every
operation, and into_back that f can be read off again. So two arrows with the same term, up to beta and eta, are the same arrow.''', defs='''
        into   : into(X) = then(second, X)
        b_then : b_then(X, Y) = m_put(Y, m_on(X, m_up))''', goals='''
        into_stay   : m_here = into(stay)
        into_then   : b_then(into(X), into(Y)) = into(then(X, Y))
        into_pair   : m_two(into(X), into(Y)) = into(pair(X, Y))
        into_first  : m_one(m_here) = into(first)
        into_second : m_other(m_here) = into(second)
        into_apply  : m_call(m_one(m_here), m_other(m_here)) = into(apply)
        into_curry  : m_lam(m_put(into(X), m_on(m_two(m_put(m_here, m_up), m_here), m_both(m_up, m_up)))) = into(curry(X))
        into_back   : then(pair(Z, stay), into(X)) = X'''),
    'categories/there_and_back_terms': dict(constant='here', on=['categories/arrows_are_terms'], use_for={
        'k_here': 't_second_def here_on deeper_def', 'k_next': 't_then_def t_first_def put_put up_on deeper_def both_on put_one here_on both_assoc',
        'k_call': 't_then_def t_pair_def t_apply_def put_call put_one put_other here_on one_two other_two',
        'k_lam': 't_curry_def deeper_def put_lam put_put both_on both_assoc here_on up_on put_one put_other one_two other_two t_under up_all keep_both',
        'k_two': 't_pair_def put_two', 'k_one': 't_then_def t_first_def put_one here_on', 'k_other': 't_then_def t_second_def put_other here_on',
        'k_unpack': 'deeper_def both_on both_assoc put_other put_one put_put here_on up_on one_two other_two'},
        about='''From terms to arrows and back to terms: nothing is lost.

On the way, all variables of a term are packed in one value: a pair of the earlier ones and the nearest. The term comes back as put(t, s), where
s takes the variables out of that pair again. deeper(s) is s for one variable more. The theorems hold for every s, so they follow the
translation down to any depth. k_unpack: if s can be undone, so can deeper(s). Going down a whole term, and through a whole list of variables,
is an induction by hand: one theorem for each kind of term, and one for one more variable.''', defs='''
        deeper  : deeper(S) = on(other(here), both(S, on(one(here), up)))''', goals='''
        k_here   : put(here, deeper(S)) = t_second
        k_next   : put(put(T, up), deeper(S)) = t_then(t_first, put(T, S))
        k_call   : put(call(T, U), S) = t_then(t_pair(put(T, S), put(U, S)), t_apply)
        k_lam    : put(lam(T), S) = t_curry(put(T, deeper(S)))
        k_two    : put(two(T, U), S) = t_pair(put(T, S), put(U, S))
        k_one    : put(one(T), S) = t_then(put(T, S), t_first)
        k_other  : put(other(T), S) = t_then(put(T, S), t_second)
        k_unpack : both(deeper(S), on(two(put(T, up), here), both(R, up))) = on(here, both(both(S, on(T, R)), up))'''),
    'sets/replacement': dict(constant='same', on=['sets/programs'], about='''Replacement and separation, for programs that are sets (Turchin, 1987, page 197).

image_of   from the pair of a program h and a set g, to a program that lets out h(x) for each x that g lets out
law        any program that respects sets: for equal regular x it gives equal things, and for regular x a regular thing
by_law     from a set g to its image under law. law_members is replacement, in Turchin's limited form: a program has to find y from x
           law_search is the same when law gives, for each x, a set of all the y that are wanted, so the program may search
test       any program that treats equal regular sets alike: it ends on both or on none. by_test lets out the x of g on which test ends
           test_members is separation. Turchin's condition is also that a search ends
same_set   equal, and both regular''', defs='''
        identity   : identity = then(fork(right_code, right_code), pev)
        its_rule   : its_rule = then(fork(left_code, left_code), seq)
        its_set    : its_set = then(fork(left_code, right_code), seq)
        with_moment : with_moment = then(fork(its_set, right_code), both)
        found      : found = then(fork(with_moment, run_code), seq)
        to_run     : to_run = then(fork(its_rule, found), both)
        image_code : image_code = then(fork(to_run, run_code), seq)
        image_of   : image_of = then(fork(image_code, same), pev)
        same_set   : same_set = and(and(solid, turn(solid)), equals)
        members    : members = and(turn(belongs), turn(solid))
        sends      : sends = computes(law)
        by_law     : by_law = then(fork(law, same), image_of)
        passes     : passes = then(computes(test), all)
        keeps      : keeps = and(same, passes)
        trying     : trying = then(fork(identity, test), both)
        keeping    : keeping = then(fork(trying, left_code), seq)
        by_test    : by_test = then(fork(keeping, same), image_of)''', axioms='''
        law_one     : only(law) = law
        law_some    : then(law, all) = all
        law_fixed   : then(all, law) = law
        sends_equal : or(then(same_set, sends), then(sends, equals)) = then(sends, equals)
        sends_solid : or(and(solid, sends), turn(solid)) = turn(solid)
        test_one    : only(test) = test
        test_some   : then(test, all) = all
        test_fixed  : then(all, test) = test
        passes_equal : or(then(same_set, passes), passes) = passes''', goals='''
        identity_fork_one : only(fork(right_code, right_code)) = fork(right_code, right_code)
        identity_one     : only(identity) = identity
        identity_some    : then(identity, all) = all
        identity_fixed   : then(all, identity) = identity
        identity_right   : then(fork(right_code, same), right) = same
        identity_run     : computes(identity) = same
        its_rule_fork_one : only(fork(left_code, left_code)) = fork(left_code, left_code)
        its_rule_one     : only(its_rule) = its_rule
        its_rule_some    : then(its_rule, all) = all
        its_rule_fixed   : then(all, its_rule) = its_rule
        its_set_fork_one : only(fork(left_code, right_code)) = fork(left_code, right_code)
        its_set_one      : only(its_set) = its_set
        its_set_some     : then(its_set, all) = all
        its_set_fixed    : then(all, its_set) = its_set
        with_moment_fork_one : only(fork(its_set, right_code)) = fork(its_set, right_code)
        with_moment_one  : only(with_moment) = with_moment
        with_moment_some : then(with_moment, all) = all
        with_moment_fixed : then(all, with_moment) = with_moment
        found_fork_one   : only(fork(with_moment, run_code)) = fork(with_moment, run_code)
        found_one        : only(found) = found
        found_some       : then(found, all) = all
        found_fixed      : then(all, found) = found
        to_run_fork_one  : only(fork(its_rule, found)) = fork(its_rule, found)
        to_run_one       : only(to_run) = to_run
        to_run_some      : then(to_run, all) = all
        to_run_fixed     : then(all, to_run) = to_run
        image_code_fork_one : only(fork(to_run, run_code)) = fork(to_run, run_code)
        image_code_one   : only(image_code) = image_code
        image_code_some  : then(image_code, all) = all
        image_code_fixed : then(all, image_code) = image_code
        image_of_fork_one : only(fork(image_code, same)) = fork(image_code, same)
        image_of_one     : only(image_of) = image_of
        image_of_some    : then(image_of, all) = all
        its_rule_run     : computes(its_rule) = then(left, left)
        its_set_run      : computes(its_set) = then(left, right)
        with_moment_run  : computes(with_moment) = fork(then(left, right), right)
        found_run        : computes(found) = then(fork(then(left, right), right), run)
        to_run_run       : computes(to_run) = fork(then(left, left), then(fork(then(left, right), right), run))
        image_code_run   : computes(image_code) = then(fork(then(left, left), then(fork(then(left, right), right), run)), run)
        regroup_back     : turn(fork(fork(left, then(right, left)), then(right, right))) = fork(then(left, left), fork(then(left, right), right))
        spread_one       : only(fork(then(left, right), right)) = fork(then(left, right), right)
        left_twice_one   : only(then(left, left)) = then(left, left)
        spread_all       : only(fork(then(left, left), fork(then(left, right), right))) = fork(then(left, left), fork(then(left, right), right))
        spread_left      : then(fork(then(left, left), fork(then(left, right), right)), left) = and(then(left, left), then(fork(then(left, right), right), all))
        on_right_turned  : turn(fork(left, then(right, X))) = fork(left, then(right, turn(X)))
        on_right_fork    : then(fork(X, Y), fork(left, then(right, Z))) = fork(X, then(Y, Z))
        spread_inner     : fork(then(left, left), then(fork(then(left, right), right), run)) = then(fork(then(left, left), fork(then(left, right), right)), fork(left, then(right, run)))
        spread_first     : then(any_input, turn(fork(fork(left, then(right, left)), then(right, right)))) = and(turn(fork(left, then(right, left))), then(all, turn(then(right, right))))
        spread_second    : turn(fork(left, then(right, left))) = and(then(left, turn(left)), then(right, then(turn(left), turn(right))))
        spread_third     : fork(left, fork(right, all)) = and(then(left, turn(left)), and(then(right, then(turn(left), turn(right))), then(all, then(turn(right), turn(right)))))
        image_input      : then(any_input, fork(then(left, left), fork(then(left, right), right))) = fork(left, fork(right, all))
        fork_yields      : then(fork(X, all), run) = then(X, yields)
        image_of_input   : then(image_of, yields) = then(fork(image_of, all), run)
        image_of_run     : then(fork(image_of, all), run) = then(any_input, computes(image_code))
        image_yields     : then(image_of, yields) = then(fork(left, then(right, yields)), run)
        image_of_not     : then(image_of, not(Y)) = not(then(image_of, Y))
        image_solid      : then(image_of, solid) = not(then(then(fork(left, then(right, yields)), run), not(solid)))
        image_members    : then(image_of, turn(belongs)) = then(and(then(image_of, solid), then(fork(left, then(right, yields)), run)), equals)
        on_the_left      : or(then(X, then(Y, all)), then(X, all)) = then(X, all)
        law_run          : computes(law) = sends
        by_law_fork_one  : only(fork(law, same)) = fork(law, same)
        by_law_one       : only(by_law) = by_law
        by_law_left      : then(fork(law, same), left) = law
        by_law_from      : then(fork(law, same), then(left, all)) = all
        by_law_reach     : or(all, then(fork(law, same), all)) = then(fork(law, same), all)
        by_law_some      : then(by_law, all) = all
        by_law_right     : then(fork(law, same), right) = same
        by_law_both      : then(fork(law, same), fork(left, then(right, yields))) = fork(law, yields)
        by_law_yields    : then(by_law, yields) = then(yields, sends)
        by_law_not       : then(by_law, not(Y)) = not(then(by_law, Y))
        by_law_solid     : then(by_law, solid) = not(then(then(yields, sends), not(solid)))
        by_law_comes     : then(by_law, turn(comes)) = and(then(by_law, solid), then(yields, sends))
        solid_never      : then(turn(solid), not(solid)) = not(all)
        apart_through    : then(and(X, turn(solid)), not(solid)) = not(all)
        members_less     : or(turn(comes), turn(solid)) = turn(solid)
        down_step        : then(and(solid, yields), X) = then(and(solid, yields), and(solid, X))
        sends_stays      : and(and(solid, sends), turn(solid)) = and(solid, sends)
        by_law_no        : then(and(solid, sends), not(solid)) = not(all)
        by_law_none      : and(solid, then(then(yields, sends), not(solid))) = not(all)
        by_law_regular   : and(solid, then(by_law, solid)) = solid
        by_law_down      : and(solid, then(by_law, turn(comes))) = then(turn(comes), sends)
        by_law_down_all  : and(solid, then(by_law, turn(belongs))) = then(then(turn(comes), sends), equals)
        solid_columns    : and(then(X, Y), turn(solid)) = then(X, and(Y, turn(solid)))
        members_down     : members = then(turn(comes), and(equals, turn(solid)))
        comes_stays      : and(turn(comes), turn(solid)) = turn(comes)
        members_same     : members = then(turn(comes), same_set)
        down_part        : or(turn(comes), turn(belongs)) = turn(belongs)
        part_both        : and(X, and(or(X, Y), or(X, Z))) = X
        members_more     : or(turn(comes), members) = members
        law_less         : or(then(turn(comes), then(sends, equals)), then(members, then(sends, equals))) = then(members, then(sends, equals))
        law_step         : or(then(same_set, then(sends, equals)), then(sends, equals)) = then(sends, equals)
        law_more         : or(then(members, then(sends, equals)), then(turn(comes), then(sends, equals))) = then(turn(comes), then(sends, equals))
        law_members      : and(solid, then(by_law, turn(belongs))) = then(members, then(sends, equals))
        law_search       : and(solid, then(then(by_law, union_of), turn(belongs))) = then(members, then(sends, turn(belongs)))
        trying_fork_one  : only(fork(identity, test)) = fork(identity, test)
        trying_one       : only(trying) = trying
        trying_some      : then(trying, all) = all
        trying_fixed     : then(all, trying) = trying
        keeping_fork_one : only(fork(trying, left_code)) = fork(trying, left_code)
        keeping_one      : only(keeping) = keeping
        keeping_some     : then(keeping, all) = all
        keeping_fixed    : then(all, keeping) = keeping
        trying_run       : computes(trying) = fork(same, computes(test))
        keeping_run      : computes(keeping) = and(same, passes)
        keeping_keeps    : computes(keeping) = keeps
        solid_same       : and(solid, same) = and(same, turn(solid))
        keeps_stays      : and(and(solid, keeps), turn(solid)) = and(solid, keeps)
        by_test_fork_one : only(fork(keeping, same)) = fork(keeping, same)
        by_test_one      : only(by_test) = by_test
        by_test_left     : then(fork(keeping, same), left) = keeping
        by_test_from     : then(fork(keeping, same), then(left, all)) = all
        by_test_reach    : or(all, then(fork(keeping, same), all)) = then(fork(keeping, same), all)
        by_test_some     : then(by_test, all) = all
        by_test_right    : then(fork(keeping, same), right) = same
        by_test_both     : then(fork(keeping, same), fork(left, then(right, yields))) = fork(keeping, yields)
        by_test_yields   : then(by_test, yields) = then(yields, keeps)
        by_test_not      : then(by_test, not(Y)) = not(then(by_test, Y))
        by_test_solid    : then(by_test, solid) = not(then(then(yields, keeps), not(solid)))
        by_test_comes    : then(by_test, turn(comes)) = and(then(by_test, solid), then(yields, keeps))
        by_test_no       : then(and(solid, keeps), not(solid)) = not(all)
        by_test_none     : and(solid, then(then(yields, keeps), not(solid))) = not(all)
        by_test_regular  : and(solid, then(by_test, solid)) = solid
        by_test_down     : and(solid, then(by_test, turn(comes))) = then(turn(comes), keeps)
        by_test_down_all : and(solid, then(by_test, turn(belongs))) = then(then(turn(comes), keeps), equals)
        passes_flat      : then(passes, all) = passes
        passes_rows      : and(passes, then(Y, Z)) = then(and(passes, Y), Z)
        same_set_turn    : turn(same_set) = same_set
        pass_moves       : then(X, and(passes, Z)) = then(and(X, turn(passes)), Z)
        pass_over        : then(X, passes) = then(and(X, turn(passes)), all)
        pass_reach       : or(and(X, turn(passes)), then(X, passes)) = then(X, passes)
        pass_there       : or(and(same_set, turn(passes)), passes) = passes
        pass_back        : or(and(same_set, passes), turn(passes)) = turn(passes)
        pass_there_in    : and(and(same_set, turn(passes)), passes) = and(same_set, turn(passes))
        pass_back_in     : and(and(same_set, passes), turn(passes)) = and(same_set, passes)
        pass_same        : and(passes, same_set) = and(same_set, turn(passes))
        keeps_set        : then(keeps, same_set) = and(passes, same_set)
        test_columns     : and(then(X, Y), turn(passes)) = then(X, and(Y, turn(passes)))
        test_right       : and(members, turn(passes)) = then(turn(comes), and(same_set, turn(passes)))
        keeps_sides      : and(keeps, turn(solid)) = and(solid, keeps)
        keeps_down       : and(then(turn(comes), keeps), turn(solid)) = then(turn(comes), keeps)
        test_left        : and(then(then(turn(comes), keeps), equals), turn(solid)) = then(then(turn(comes), keeps), same_set)
        test_members     : and(and(solid, then(by_test, turn(belongs))), turn(solid)) = and(members, turn(passes))''', use_for={
            'identity_fork_one': 'only_fork right_code_one right_code_one same_only',
            'identity_one': 'identity_def only_then identity_fork_one pev_one',
            'identity_some': 'identity_def then_assoc pev_some pair_all right_code_one right_code_one right_code_some right_code_some and_same same_only same_then and_all',
            'identity_fixed': 'identity_def then_assoc fixed_fork right_code_fixed right_code_fixed',
            'identity_right': 'fork_right right_code_some and_all and_turn',
            'identity_run': 'identity_def pev_run right_code_fixed point_run right_run identity_right',
            'its_rule_fork_one': 'only_fork left_code_one left_code_one same_only',
            'its_rule_one': 'its_rule_def only_then its_rule_fork_one seq_one',
            'its_rule_some': 'its_rule_def then_assoc seq_some pair_all left_code_one left_code_one left_code_some left_code_some and_same same_only same_then and_all',
            'its_rule_fixed': 'its_rule_def then_assoc fixed_fork left_code_fixed left_code_fixed',
            'its_set_fork_one': 'only_fork left_code_one right_code_one same_only',
            'its_set_one': 'its_set_def only_then its_set_fork_one seq_one',
            'its_set_some': 'its_set_def then_assoc seq_some pair_all left_code_one right_code_one left_code_some right_code_some and_same same_only same_then and_all',
            'its_set_fixed': 'its_set_def then_assoc fixed_fork left_code_fixed right_code_fixed',
            'with_moment_fork_one': 'only_fork its_set_one right_code_one same_only',
            'with_moment_one': 'with_moment_def only_then with_moment_fork_one both_one',
            'with_moment_some': 'with_moment_def then_assoc both_some pair_all its_set_one right_code_one its_set_some right_code_some and_same same_only same_then and_all',
            'with_moment_fixed': 'with_moment_def then_assoc fixed_fork its_set_fixed right_code_fixed',
            'found_fork_one': 'only_fork with_moment_one run_code_one same_only',
            'found_one': 'found_def only_then found_fork_one seq_one',
            'found_some': 'found_def then_assoc seq_some pair_all with_moment_one run_code_one with_moment_some run_code_some and_same same_only same_then and_all',
            'found_fixed': 'found_def then_assoc fixed_fork with_moment_fixed run_code_fixed',
            'to_run_fork_one': 'only_fork its_rule_one found_one same_only',
            'to_run_one': 'to_run_def only_then to_run_fork_one both_one',
            'to_run_some': 'to_run_def then_assoc both_some pair_all its_rule_one found_one its_rule_some found_some and_same same_only same_then and_all',
            'to_run_fixed': 'to_run_def then_assoc fixed_fork its_rule_fixed found_fixed',
            'image_code_fork_one': 'only_fork to_run_one run_code_one same_only',
            'image_code_one': 'image_code_def only_then image_code_fork_one seq_one',
            'image_code_some': 'image_code_def then_assoc seq_some pair_all to_run_one run_code_one to_run_some run_code_some and_same same_only same_then and_all',
            'image_code_fixed': 'image_code_def then_assoc fixed_fork to_run_fixed run_code_fixed',
            'image_of_fork_one': 'only_fork image_code_one same_only same_only',
            'image_of_one': 'image_of_def only_then image_of_fork_one pev_one',
            'image_of_some': 'image_of_def then_assoc pev_some pair_all image_code_one same_only image_code_some same_some and_same same_only same_then and_all',
            'its_rule_run': 'its_rule_def seq_run left_code_fixed point_run left_run',
            'its_set_run': 'its_set_def seq_run right_code_fixed point_run left_run right_run',
            'with_moment_run': 'with_moment_def both_run its_set_run right_run',
            'found_run': 'found_def seq_run run_code_fixed point_run with_moment_run run_code_run',
            'to_run_run': 'to_run_def both_run its_rule_run found_run',
            'image_code_run': 'image_code_def seq_run run_code_fixed point_run to_run_run run_code_run',
            'regroup_back': 'regroup_turned turn_turn',
            'spread_one': 'only_fork only_then left_one right_one',
            'left_twice_one': 'only_then left_one',
            'spread_all': 'only_fork spread_one left_twice_one',
            'spread_left': 'fork_left',
            'on_right_turned': 'fork_def turn_and turn_then turn_turn then_assoc',
            'on_right_fork': 'on_right_turned fork_match fork_def turn_then turn_turn then_assoc',
            'spread_inner': 'on_right_fork',
            'spread_first': 'any_input_def fork_match same_then',
            'spread_second': 'fork_def turn_and turn_then turn_turn then_assoc',
            'spread_third': 'fork_def and_turned_right then_assoc',
            'image_input': 'regroup_back spread_first spread_second spread_third turn_then and_assoc',
            'fork_yields': 'fork_input yields_def then_assoc',
            'image_of_input': 'yields_def then_assoc input_after_map image_of_one image_of_some',
            'image_of_run': 'image_of_def pev_on image_code_fixed point_run any_input_def',
            'image_yields': 'image_of_input image_of_run image_code_run spread_inner image_input on_right_fork fork_yields then_assoc',
            'image_of_not': 'map_not image_of_one image_of_some and_all and_turn',
            'image_solid': 'solid_is image_of_not image_yields then_assoc',
            'image_members': 'down_belongs then_assoc comes_solid over_only image_of_one image_yields',
            'on_the_left': 'more_then or_all or_turn',
            'law_run': 'sends_def',
            'by_law_fork_one': 'only_fork law_one same_only',
            'by_law_one': 'by_law_def only_then by_law_fork_one image_of_one',
            'by_law_left': 'fork_left same_some and_all and_turn',
            'by_law_from': 'then_assoc by_law_left law_some',
            'by_law_reach': 'by_law_from on_the_left',
            'by_law_some': 'by_law_def then_assoc image_of_some by_law_reach or_all or_turn',
            'by_law_right': 'fork_right law_some and_all and_turn',
            'by_law_both': 'on_right_fork same_then',
            'by_law_yields': 'by_law_def then_assoc image_yields by_law_both law_fixed point_run law_run',
            'by_law_not': 'map_not by_law_one by_law_some and_all and_turn',
            'by_law_solid': 'solid_is by_law_not by_law_yields then_assoc',
            'by_law_comes': 'comes_solid over_only by_law_one by_law_yields',
            'solid_never': 'rows_apart solid_flat',
            'apart_through': 'solid_never less_then or_and and_turn or_turn or_none',
            'members_less': 'comes_solid solid_stays or_and and_turn or_turn',
            'down_step': 'solid_moves solid_stays',
            'sends_stays': 'sends_solid and_or and_turn',
            'by_law_no': 'sends_stays apart_through',
            'by_law_none': 'solid_rows down_step by_law_no then_none then_assoc',
            'by_law_regular': 'by_law_solid by_law_none cut_right or_none or_turn',
            'by_law_down': 'by_law_comes and_assoc by_law_regular solid_rows comes_solid',
            'by_law_down_all': 'down_belongs then_assoc solid_rows by_law_down',
            'solid_columns': 'solid_rows turn_and turn_then turn_turn and_turn',
            'members_down': 'members_def down_belongs solid_columns',
            'comes_stays': 'members_less and_or',
            'members_same': 'members_down same_set_def solid_moves comes_stays and_assoc and_turn',
            'down_part': 'comes_belongs turn_or',
            'part_both': 'and_or and_assoc',
            'members_more': 'members_def down_part members_less over_and',
            'law_less': 'members_more then_or',
            'law_step': 'sends_equal then_or then_assoc equals_two',
            'law_more': 'members_same then_assoc law_step then_or_right',
            'law_members': 'by_law_down_all law_less law_more or_turn then_assoc',
            'law_search': 'solid_rows then_assoc union_members law_members equals_members',
            'trying_fork_one': 'only_fork identity_one test_one same_only',
            'trying_one': 'trying_def only_then trying_fork_one both_one',
            'trying_some': 'trying_def then_assoc both_some pair_all identity_one test_one identity_some test_some and_same same_only same_then and_all',
            'trying_fixed': 'trying_def then_assoc fixed_fork identity_fixed test_fixed',
            'keeping_fork_one': 'only_fork trying_one left_code_one same_only',
            'keeping_one': 'keeping_def only_then keeping_fork_one seq_one',
            'keeping_some': 'keeping_def then_assoc seq_some pair_all trying_one left_code_one trying_some left_code_some and_same same_only same_then and_all',
            'keeping_fixed': 'keeping_def then_assoc fixed_fork trying_fixed left_code_fixed',
            'trying_run': 'trying_def both_run identity_run',
            'keeping_run': 'keeping_def seq_run left_code_fixed point_run trying_run left_run fork_left passes_def',
            'keeping_keeps': 'keeping_run keeps_def',
            'solid_same': 'solid_moves same_then then_same',
            'keeps_stays': 'keeps_def solid_same and_assoc and_turn and_same',
            'by_test_fork_one': 'only_fork keeping_one same_only',
            'by_test_one': 'by_test_def only_then by_test_fork_one image_of_one',
            'by_test_left': 'fork_left same_some and_all and_turn',
            'by_test_from': 'then_assoc by_test_left keeping_some',
            'by_test_reach': 'by_test_from on_the_left',
            'by_test_some': 'by_test_def then_assoc image_of_some by_test_reach or_all or_turn',
            'by_test_right': 'fork_right keeping_some and_all and_turn',
            'by_test_both': 'on_right_fork same_then',
            'by_test_yields': 'by_test_def then_assoc image_yields by_test_both keeping_fixed point_run keeping_keeps',
            'by_test_not': 'map_not by_test_one by_test_some and_all and_turn',
            'by_test_solid': 'solid_is by_test_not by_test_yields then_assoc',
            'by_test_comes': 'comes_solid over_only by_test_one by_test_yields',
            'by_test_no': 'keeps_stays apart_through',
            'by_test_none': 'solid_rows down_step by_test_no then_none then_assoc',
            'by_test_regular': 'by_test_solid by_test_none cut_right or_none or_turn',
            'by_test_down': 'by_test_comes and_assoc by_test_regular solid_rows comes_solid',
            'by_test_down_all': 'down_belongs then_assoc solid_rows by_test_down',
            'passes_flat': 'passes_def then_assoc all_all',
            'passes_rows': 'passes_flat rows',
            'same_set_turn': 'same_set_def turn_and turn_turn equals_turn and_turn',
            'pass_moves': 'middle passes_flat',
            'pass_over': 'pass_moves passes_flat and_all',
            'pass_reach': 'pass_over rows_reach',
            'pass_there': 'pass_reach passes_equal or_assoc',
            'pass_back': 'pass_there same_set_turn turn_and turn_or turn_turn',
            'pass_there_in': 'pass_there and_or',
            'pass_back_in': 'pass_back and_or',
            'pass_same': 'pass_there_in pass_back_in and_assoc and_turn',
            'keeps_set': 'keeps_def passes_rows and_turn same_then',
            'test_columns': 'passes_rows turn_and turn_then turn_turn and_turn',
            'test_right': 'members_same test_columns',
            'keeps_sides': 'keeps_def solid_same and_assoc and_turn',
            'keeps_down': 'solid_columns keeps_sides solid_moves comes_stays',
            'test_left': 'same_set_def solid_columns solid_moves keeps_down and_assoc and_turn',
            'test_members': 'by_test_down_all test_left test_right keeps_set pass_same then_assoc',
        }),
    'sets/infinity': dict(constant='same', on=['sets/replacement'], about='''A program that lets out 0, and with every x also x with x added (Turchin's inf, 1987): the axiom of infinity.

grow       from x to x with x added, with the programs of sets/programs
grow_code  the same as a program, made of the codes of its parts
counting   one round: from (x . (b . m)) to (b . (grow x . m)). repeat goes on while b is yes, so the moment says how many rounds
further      lets out x for every x that takes one round or more from 0
numbers    0, and all that further lets out
body_is    says what the program is that programs/loops leaves open. It is a choice and adds nothing new''', defs='''
        doubled      : doubled = fork(same, same)
        alone     : alone = then(doubled, two_of)
        and_itself : and_itself = then(fork(same, alone), two_of)
        grow       : grow = then(and_itself, union_of)
        say_two    : say_two = then(fork(left_code, two_code), pev)
        say_union  : say_union = then(fork(left_code, union_code), pev)
        two_pair   : two_pair = then(fork(say_two, identity), both)
        two_made   : two_made = then(fork(two_pair, pev_code), seq)
        union_pair : union_pair = then(fork(say_union, identity), both)
        union_made : union_made = then(fork(union_pair, pev_code), seq)
        twice_code : twice_code = then(fork(identity, identity), both)
        single_code : single_code = then(fork(twice_code, two_made), seq)
        with_single : with_single = then(fork(identity, single_code), both)
        itself_code : itself_code = then(fork(with_single, two_made), seq)
        grow_code  : grow_code = then(fork(itself_code, union_made), seq)
        grow_first  : grow_first = then(fork(left_code, grow_code), seq)
        next_state : next_state = then(fork(grow_first, second_right), both)
        counting   : counting = then(fork(second_left, next_state), both)
        climb      : climb = then(counting, repeat)
        climb_out  : climb_out = then(fork(climb, left_code), seq)
        further      : further = then(fork(climb_out, silent), pev)
        silent_two : silent_two = then(silent, alone)
        numbers_pair : numbers_pair = then(fork(silent_two, further), two_of)
        numbers    : numbers = then(numbers_pair, union_of)
        rise       : rise = then(star(grow), any_input)
        climbs     : climbs = then(any_input, star(step))''', axioms='''
        body_is    : body = counting''', goals='''
        doubled_one      : only(doubled) = doubled
        alone_one        : only(alone) = alone
        grow_pair_one    : only(fork(same, alone)) = fork(same, alone)
        and_itself_one   : only(and_itself) = and_itself
        grow_one         : only(grow) = grow
        doubled_some     : then(doubled, all) = all
        alone_some       : then(alone, all) = all
        and_itself_some  : then(and_itself, all) = all
        grow_some        : then(grow, all) = all
        doubled_pair     : then(doubled, or(left, right)) = same
        grow_pair        : then(fork(same, alone), or(left, right)) = or(same, alone)
        alone_yields     : then(alone, yields) = same
        itself_yields    : then(and_itself, yields) = or(same, alone)
        grow_yields      : then(grow, yields) = or(yields, same)
        two_code_said    : then(fork(two_code, same), left) = two_code
        union_code_said  : then(fork(union_code, same), left) = union_code
        say_two_fork_one : only(fork(left_code, two_code)) = fork(left_code, two_code)
        say_two_one      : only(say_two) = say_two
        say_two_some     : then(say_two, all) = all
        say_two_fixed    : then(all, say_two) = say_two
        say_two_run      : computes(say_two) = two_code
        say_union_fork_one : only(fork(left_code, union_code)) = fork(left_code, union_code)
        say_union_one    : only(say_union) = say_union
        say_union_some   : then(say_union, all) = all
        say_union_fixed  : then(all, say_union) = say_union
        say_union_run    : computes(say_union) = union_code
        two_pair_fork_one : only(fork(say_two, identity)) = fork(say_two, identity)
        two_pair_one     : only(two_pair) = two_pair
        two_pair_some    : then(two_pair, all) = all
        two_pair_fixed   : then(all, two_pair) = two_pair
        two_pair_run     : computes(two_pair) = fork(two_code, same)
        two_made_fork_one : only(fork(two_pair, pev_code)) = fork(two_pair, pev_code)
        two_made_one     : only(two_made) = two_made
        two_made_some    : then(two_made, all) = all
        two_made_fixed   : then(all, two_made) = two_made
        two_made_run     : computes(two_made) = two_of
        union_pair_fork_one : only(fork(say_union, identity)) = fork(say_union, identity)
        union_pair_one   : only(union_pair) = union_pair
        union_pair_some  : then(union_pair, all) = all
        union_pair_fixed : then(all, union_pair) = union_pair
        union_pair_run   : computes(union_pair) = fork(union_code, same)
        union_made_fork_one : only(fork(union_pair, pev_code)) = fork(union_pair, pev_code)
        union_made_one   : only(union_made) = union_made
        union_made_some  : then(union_made, all) = all
        union_made_fixed : then(all, union_made) = union_made
        union_made_run   : computes(union_made) = union_of
        twice_code_fork_one : only(fork(identity, identity)) = fork(identity, identity)
        twice_code_one   : only(twice_code) = twice_code
        twice_code_some  : then(twice_code, all) = all
        twice_code_fixed : then(all, twice_code) = twice_code
        twice_code_run   : computes(twice_code) = doubled
        single_code_fork_one : only(fork(twice_code, two_made)) = fork(twice_code, two_made)
        single_code_one  : only(single_code) = single_code
        single_code_some : then(single_code, all) = all
        single_code_fixed : then(all, single_code) = single_code
        single_code_run  : computes(single_code) = alone
        with_single_fork_one : only(fork(identity, single_code)) = fork(identity, single_code)
        with_single_one  : only(with_single) = with_single
        with_single_some : then(with_single, all) = all
        with_single_fixed : then(all, with_single) = with_single
        with_single_run  : computes(with_single) = fork(same, alone)
        itself_code_fork_one : only(fork(with_single, two_made)) = fork(with_single, two_made)
        itself_code_one  : only(itself_code) = itself_code
        itself_code_some : then(itself_code, all) = all
        itself_code_fixed : then(all, itself_code) = itself_code
        itself_code_run  : computes(itself_code) = and_itself
        grow_code_fork_one : only(fork(itself_code, union_made)) = fork(itself_code, union_made)
        grow_code_one    : only(grow_code) = grow_code
        grow_code_some   : then(grow_code, all) = all
        grow_code_fixed  : then(all, grow_code) = grow_code
        grow_code_run    : computes(grow_code) = grow
        grow_first_fork_one : only(fork(left_code, grow_code)) = fork(left_code, grow_code)
        grow_first_one   : only(grow_first) = grow_first
        grow_first_some  : then(grow_first, all) = all
        grow_first_fixed : then(all, grow_first) = grow_first
        grow_first_run   : computes(grow_first) = then(left, grow)
        next_state_fork_one : only(fork(grow_first, second_right)) = fork(grow_first, second_right)
        next_state_one   : only(next_state) = next_state
        next_state_some  : then(next_state, all) = all
        next_state_fixed : then(all, next_state) = next_state
        next_state_run   : computes(next_state) = fork(then(left, grow), then(right, right))
        counting_fork_one : only(fork(second_left, next_state)) = fork(second_left, next_state)
        counting_one     : only(counting) = counting
        counting_some    : then(counting, all) = all
        counting_fixed   : then(all, counting) = counting
        counting_run     : computes(counting) = fork(then(right, left), fork(then(left, grow), then(right, right)))
        climb_run        : computes(climb) = loop(step, stop)
        fork_back        : turn(fork(X, Y)) = and(then(left, turn(X)), then(right, turn(Y)))
        next_flat        : fork(then(left, grow), then(right, right)) = and(then(left, then(grow, turn(left))), then(right, then(right, turn(right))))
        right_and        : and(then(right, X), and(Y, then(right, Z))) = and(Y, then(right, and(X, Z)))
        yes_turned       : then(turn(yes), all) = turn(yes)
        when_yes_is      : when(yes) = turn(fork(yes, same))
        step_is          : step = and(then(then(right, left), turn(yes)), fork(then(left, grow), then(right, right)))
        step_flat        : step = and(then(left, then(grow, turn(left))), then(right, and(then(left, turn(yes)), then(right, turn(right)))))
        step_turned      : step = turn(fork(then(left, turn(grow)), fork(yes, right)))
        yes_column       : then(all, turn(yes)) = all
        start_step_open  : then(any_input, step) = and(then(grow, turn(left)), then(all, turn(right)))
        start_step       : then(any_input, step) = then(grow, any_input)
        no_turned        : then(turn(no), all) = turn(no)
        when_no_is       : when(no) = turn(fork(no, same))
        stop_is          : stop = and(then(then(right, left), turn(no)), fork(then(left, grow), then(right, right)))
        stop_flat        : stop = and(then(left, then(grow, turn(left))), then(right, and(then(left, turn(no)), then(right, turn(right)))))
        stop_turned      : stop = turn(fork(then(left, turn(grow)), fork(no, right)))
        no_column        : then(all, turn(no)) = all
        start_stop_open  : then(any_input, stop) = and(then(grow, turn(left)), then(all, turn(right)))
        start_stop       : then(any_input, stop) = then(grow, any_input)
        rise_start       : or(any_input, rise) = rise
        rise_step        : then(rise, step) = then(then(star(grow), grow), any_input)
        rise_less        : or(then(rise, step), rise) = rise
        rise_inside      : or(step, inside(rise, rise)) = inside(rise, rise)
        rise_star        : or(star(step), inside(rise, rise)) = inside(rise, rise)
        rise_rounds      : or(then(rise, star(step)), rise) = rise
        climbs_less      : or(climbs, rise) = rise
        climbs_start     : or(any_input, climbs) = climbs
        climbs_step      : or(then(grow, climbs), climbs) = climbs
        climbs_turned    : or(then(turn(climbs), turn(grow)), turn(climbs)) = turn(climbs)
        climbs_inside    : or(turn(grow), inside(turn(climbs), turn(climbs))) = inside(turn(climbs), turn(climbs))
        climbs_star      : or(turn(star(grow)), inside(turn(climbs), turn(climbs))) = inside(turn(climbs), turn(climbs))
        climbs_back      : or(then(turn(climbs), turn(star(grow))), turn(climbs)) = turn(climbs)
        climbs_steps     : or(then(star(grow), climbs), climbs) = climbs
        rise_climbs      : or(rise, climbs) = climbs
        same_climb       : then(any_input, star(step)) = then(star(grow), any_input)
        input_left       : then(any_input, left) = same
        climb_all        : then(any_input, then(loop(step, stop), left)) = then(star(grow), grow)
        climb_one        : only(climb) = climb
        climb_some       : then(climb, all) = all
        climb_fixed      : then(all, climb) = climb
        climb_out_fork_one : only(fork(climb, left_code)) = fork(climb, left_code)
        climb_out_one    : only(climb_out) = climb_out
        climb_out_some   : then(climb_out, all) = all
        climb_out_fixed  : then(all, climb_out) = climb_out
        climb_out_run    : computes(climb_out) = then(loop(step, stop), left)
        further_fork_one : only(fork(climb_out, silent)) = fork(climb_out, silent)
        further_one      : only(further) = further
        further_some     : then(further, all) = all
        further_input    : then(further, yields) = then(fork(further, all), run)
        further_run      : then(fork(further, all), run) = then(fork(silent, all), computes(climb_out))
        further_yields   : then(further, yields) = then(silent, then(star(grow), grow))
        silent_two_one   : only(silent_two) = silent_two
        silent_two_some  : then(silent_two, all) = all
        numbers_fork_one : only(fork(silent_two, further)) = fork(silent_two, further)
        numbers_pair_one : only(numbers_pair) = numbers_pair
        numbers_pair_some : then(numbers_pair, all) = all
        numbers_one      : only(numbers) = numbers
        numbers_some     : then(numbers, all) = all
        silent_two_yields : then(silent_two, yields) = silent
        numbers_pair_yields : then(numbers_pair, yields) = or(silent_two, further)
        numbers_first    : then(numbers, yields) = or(silent, then(silent, then(star(grow), grow)))
        star_last        : star(X) = or(same, then(star(X), X))
        numbers_yields   : then(numbers, yields) = then(silent, star(grow))
        grow_not         : then(grow, not(Y)) = not(then(grow, Y))
        numbers_not      : then(numbers, not(Y)) = not(then(numbers, Y))
        grow_deep        : then(grow, solid) = not(then(then(grow, yields), not(solid)))
        numbers_deep     : then(numbers, solid) = not(then(then(numbers, yields), not(solid)))
        grow_solid       : then(grow, solid) = solid
        grow_not_solid   : then(grow, not(solid)) = not(solid)
        spoil_back       : or(then(turn(not(solid)), turn(grow)), turn(not(solid))) = turn(not(solid))
        spoil_inside     : or(turn(grow), inside(turn(not(solid)), turn(not(solid)))) = inside(turn(not(solid)), turn(not(solid)))
        spoil_star       : or(turn(star(grow)), inside(turn(not(solid)), turn(not(solid)))) = inside(turn(not(solid)), turn(not(solid)))
        spoil_turned     : or(then(turn(not(solid)), turn(star(grow))), turn(not(solid))) = turn(not(solid))
        spoil_less       : or(then(star(grow), not(solid)), not(solid)) = not(solid)
        spoil_more       : or(not(solid), then(star(grow), not(solid))) = then(star(grow), not(solid))
        spoil            : then(star(grow), not(solid)) = not(solid)
        numbers_solid    : then(numbers, solid) = all
        numbers_comes    : then(numbers, turn(comes)) = then(silent, star(grow))
        numbers_members  : then(numbers, turn(belongs)) = then(then(silent, star(grow)), equals)
        zero_first       : or(silent, then(silent, star(grow))) = then(silent, star(grow))
        zero_next        : or(then(silent, star(grow)), then(then(silent, star(grow)), equals)) = then(then(silent, star(grow)), equals)
        numbers_zero     : or(silent, then(numbers, turn(belongs))) = then(numbers, turn(belongs))
        grow_comes       : then(grow, turn(comes)) = or(turn(comes), and(solid, same))
        solid_equals     : then(and(solid, same), equals) = and(solid, equals)
        grow_members     : then(grow, turn(belongs)) = or(turn(belongs), and(solid, equals))
        set_equal        : or(same_set, equals) = equals
        set_solid        : or(same_set, and(solid, equals)) = and(solid, equals)
        set_old          : or(then(same_set, turn(belongs)), turn(belongs)) = turn(belongs)
        set_new_less     : or(then(same_set, and(solid, equals)), then(same_set, equals)) = then(same_set, equals)
        set_new_more     : or(then(same_set, equals), and(solid, equals)) = and(solid, equals)
        set_new          : or(then(same_set, and(solid, equals)), and(solid, equals)) = and(solid, equals)
        two_under        : or(or(X, Y), or(or(X, Z), or(Y, W))) = or(or(X, Z), or(Y, W))
        set_members      : or(then(same_set, then(grow, turn(belongs))), then(grow, turn(belongs))) = then(grow, turn(belongs))
        between_turn     : turn(then(turn(grow), then(same_set, grow))) = then(turn(grow), then(same_set, grow))
        between_less     : or(then(then(turn(grow), then(same_set, grow)), turn(belongs)), then(turn(grow), then(grow, turn(belongs)))) = then(turn(grow), then(grow, turn(belongs)))
        grow_back        : or(then(turn(grow), then(grow, turn(belongs))), turn(belongs)) = turn(belongs)
        between_members  : or(then(then(turn(grow), then(same_set, grow)), turn(belongs)), turn(belongs)) = turn(belongs)
        between_belongs  : or(then(belongs, then(turn(grow), then(same_set, grow))), belongs) = belongs
        between_inside   : or(then(turn(grow), then(same_set, grow)), included) = included
        between_turned   : or(then(turn(grow), then(same_set, grow)), turn(included)) = turn(included)
        between_equals   : or(then(turn(grow), then(same_set, grow)), equals) = equals
        grow_modular     : or(then(same_set, grow), then(grow, then(turn(grow), then(same_set, grow)))) = then(grow, then(turn(grow), then(same_set, grow)))
        grow_equal       : or(then(same_set, grow), then(grow, equals)) = then(grow, equals)
        numbers_sides    : and(then(silent, star(grow)), turn(solid)) = then(silent, star(grow))
        numbers_set      : and(then(then(silent, star(grow)), equals), turn(solid)) = then(then(silent, star(grow)), same_set)
        numbers_next     : or(then(then(silent, star(grow)), grow), then(silent, star(grow))) = then(silent, star(grow))
        closed_a         : or(then(then(silent, star(grow)), then(same_set, grow)), then(then(silent, star(grow)), then(grow, equals))) = then(then(silent, star(grow)), then(grow, equals))
        closed_b         : or(then(then(silent, star(grow)), then(grow, equals)), then(then(silent, star(grow)), equals)) = then(then(silent, star(grow)), equals)
        closed_c         : or(then(then(then(silent, star(grow)), same_set), grow), then(then(silent, star(grow)), equals)) = then(then(silent, star(grow)), equals)
        numbers_grow     : or(then(and(then(numbers, turn(belongs)), turn(solid)), grow), then(numbers, turn(belongs))) = then(numbers, turn(belongs))''', use_for={
            'doubled_one': 'doubled_def only_fork same_only',
            'alone_one': 'alone_def only_then doubled_one two_of_one',
            'grow_pair_one': 'only_fork same_only alone_one',
            'and_itself_one': 'and_itself_def only_then grow_pair_one two_of_one',
            'grow_one': 'grow_def only_then and_itself_one union_of_one',
            'doubled_some': 'doubled_def fork_sides_same same_some and_same',
            'alone_some': 'alone_def then_assoc two_of_some doubled_some',
            'and_itself_some': 'and_itself_def then_assoc two_of_some fork_sides_same same_some alone_some and_same',
            'grow_some': 'grow_def then_assoc and_itself_some union_of_some',
            'doubled_pair': 'doubled_def then_or_right fork_left fork_right same_some and_all and_turn or_same',
            'grow_pair': 'then_or_right fork_left fork_right same_some alone_some and_all and_turn',
            'alone_yields': 'alone_def then_assoc two_yields doubled_pair',
            'itself_yields': 'and_itself_def then_assoc two_yields grow_pair',
            'grow_yields': 'grow_def then_assoc union_yields itself_yields then_or same_then alone_yields',
            'two_code_said': 'fork_left same_some and_all',
            'union_code_said': 'fork_left same_some and_all',
            'say_two_fork_one': 'only_fork left_code_one two_code_one same_only',
            'say_two_one': 'say_two_def only_then say_two_fork_one pev_one',
            'say_two_some': 'say_two_def then_assoc pev_some pair_all left_code_one two_code_one left_code_some two_code_some and_same same_only same_then and_all',
            'say_two_fixed': 'say_two_def then_assoc fixed_fork left_code_fixed two_code_fixed',
            'say_two_run': 'say_two_def pev_run left_code_fixed point_run left_run two_code_said',
            'say_union_fork_one': 'only_fork left_code_one union_code_one same_only',
            'say_union_one': 'say_union_def only_then say_union_fork_one pev_one',
            'say_union_some': 'say_union_def then_assoc pev_some pair_all left_code_one union_code_one left_code_some union_code_some and_same same_only same_then and_all',
            'say_union_fixed': 'say_union_def then_assoc fixed_fork left_code_fixed union_code_fixed',
            'say_union_run': 'say_union_def pev_run left_code_fixed point_run left_run union_code_said',
            'two_pair_fork_one': 'only_fork say_two_one identity_one same_only',
            'two_pair_one': 'two_pair_def only_then two_pair_fork_one both_one',
            'two_pair_some': 'two_pair_def then_assoc both_some pair_all say_two_one identity_one say_two_some identity_some and_same same_only same_then and_all',
            'two_pair_fixed': 'two_pair_def then_assoc fixed_fork say_two_fixed identity_fixed',
            'two_pair_run': 'two_pair_def both_run say_two_run identity_run',
            'two_made_fork_one': 'only_fork two_pair_one pev_code_one same_only',
            'two_made_one': 'two_made_def only_then two_made_fork_one seq_one',
            'two_made_some': 'two_made_def then_assoc seq_some pair_all two_pair_one pev_code_one two_pair_some pev_code_some and_same same_only same_then and_all',
            'two_made_fixed': 'two_made_def then_assoc fixed_fork two_pair_fixed pev_code_fixed',
            'two_made_run': 'two_made_def seq_run pev_code_fixed point_run two_pair_run pev_code_run two_of_def',
            'union_pair_fork_one': 'only_fork say_union_one identity_one same_only',
            'union_pair_one': 'union_pair_def only_then union_pair_fork_one both_one',
            'union_pair_some': 'union_pair_def then_assoc both_some pair_all say_union_one identity_one say_union_some identity_some and_same same_only same_then and_all',
            'union_pair_fixed': 'union_pair_def then_assoc fixed_fork say_union_fixed identity_fixed',
            'union_pair_run': 'union_pair_def both_run say_union_run identity_run',
            'union_made_fork_one': 'only_fork union_pair_one pev_code_one same_only',
            'union_made_one': 'union_made_def only_then union_made_fork_one seq_one',
            'union_made_some': 'union_made_def then_assoc seq_some pair_all union_pair_one pev_code_one union_pair_some pev_code_some and_same same_only same_then and_all',
            'union_made_fixed': 'union_made_def then_assoc fixed_fork union_pair_fixed pev_code_fixed',
            'union_made_run': 'union_made_def seq_run pev_code_fixed point_run union_pair_run pev_code_run union_of_def',
            'twice_code_fork_one': 'only_fork identity_one identity_one same_only',
            'twice_code_one': 'twice_code_def only_then twice_code_fork_one both_one',
            'twice_code_some': 'twice_code_def then_assoc both_some pair_all identity_one identity_one identity_some identity_some and_same same_only same_then and_all',
            'twice_code_fixed': 'twice_code_def then_assoc fixed_fork identity_fixed identity_fixed',
            'twice_code_run': 'twice_code_def both_run identity_run doubled_def',
            'single_code_fork_one': 'only_fork twice_code_one two_made_one same_only',
            'single_code_one': 'single_code_def only_then single_code_fork_one seq_one',
            'single_code_some': 'single_code_def then_assoc seq_some pair_all twice_code_one two_made_one twice_code_some two_made_some and_same same_only same_then and_all',
            'single_code_fixed': 'single_code_def then_assoc fixed_fork twice_code_fixed two_made_fixed',
            'single_code_run': 'single_code_def seq_run two_made_fixed point_run twice_code_run two_made_run alone_def',
            'with_single_fork_one': 'only_fork identity_one single_code_one same_only',
            'with_single_one': 'with_single_def only_then with_single_fork_one both_one',
            'with_single_some': 'with_single_def then_assoc both_some pair_all identity_one single_code_one identity_some single_code_some and_same same_only same_then and_all',
            'with_single_fixed': 'with_single_def then_assoc fixed_fork identity_fixed single_code_fixed',
            'with_single_run': 'with_single_def both_run identity_run single_code_run',
            'itself_code_fork_one': 'only_fork with_single_one two_made_one same_only',
            'itself_code_one': 'itself_code_def only_then itself_code_fork_one seq_one',
            'itself_code_some': 'itself_code_def then_assoc seq_some pair_all with_single_one two_made_one with_single_some two_made_some and_same same_only same_then and_all',
            'itself_code_fixed': 'itself_code_def then_assoc fixed_fork with_single_fixed two_made_fixed',
            'itself_code_run': 'itself_code_def seq_run two_made_fixed point_run with_single_run two_made_run and_itself_def',
            'grow_code_fork_one': 'only_fork itself_code_one union_made_one same_only',
            'grow_code_one': 'grow_code_def only_then grow_code_fork_one seq_one',
            'grow_code_some': 'grow_code_def then_assoc seq_some pair_all itself_code_one union_made_one itself_code_some union_made_some and_same same_only same_then and_all',
            'grow_code_fixed': 'grow_code_def then_assoc fixed_fork itself_code_fixed union_made_fixed',
            'grow_code_run': 'grow_code_def seq_run union_made_fixed point_run itself_code_run union_made_run grow_def',
            'grow_first_fork_one': 'only_fork left_code_one grow_code_one same_only',
            'grow_first_one': 'grow_first_def only_then grow_first_fork_one seq_one',
            'grow_first_some': 'grow_first_def then_assoc seq_some pair_all left_code_one grow_code_one left_code_some grow_code_some and_same same_only same_then and_all',
            'grow_first_fixed': 'grow_first_def then_assoc fixed_fork left_code_fixed grow_code_fixed',
            'grow_first_run': 'grow_first_def seq_run grow_code_fixed point_run left_run grow_code_run',
            'next_state_fork_one': 'only_fork grow_first_one second_right_one same_only',
            'next_state_one': 'next_state_def only_then next_state_fork_one both_one',
            'next_state_some': 'next_state_def then_assoc both_some pair_all grow_first_one second_right_one grow_first_some second_right_some and_same same_only same_then and_all',
            'next_state_fixed': 'next_state_def then_assoc fixed_fork grow_first_fixed second_right_fixed',
            'next_state_run': 'next_state_def both_run grow_first_run second_right_run',
            'counting_fork_one': 'only_fork second_left_one next_state_one same_only',
            'counting_one': 'counting_def only_then counting_fork_one both_one',
            'counting_some': 'counting_def then_assoc both_some pair_all second_left_one next_state_one second_left_some next_state_some and_same same_only same_then and_all',
            'counting_fixed': 'counting_def then_assoc fixed_fork second_left_fixed next_state_fixed',
            'counting_run': 'counting_def both_run second_left_run next_state_run',
            'climb_run': 'climb_def body_is repeat_body',
            'fork_back': 'fork_def turn_and turn_then turn_turn',
            'next_flat': 'fork_def then_assoc',
            'right_and': 'regroup_right and_assoc and_turn',
            'yes_turned': 'yes_fixed turn_then turn_all',
            'when_yes_is': 'when_def fork_back yes_turned turn_same then_same and_turn',
            'step_is': 'step_def body_is counting_run when_yes_is fork_match turn_same then_same',
            'step_flat': 'step_is next_flat right_and then_assoc',
            'step_turned': 'step_flat fork_back turn_then turn_turn',
            'yes_column': 'yes_some turn_then turn_all',
            'start_step_open': 'any_input_def step_turned fork_match same_then turn_then turn_turn all_turned yes_column and_all and_turn',
            'start_step': 'start_step_open fork_input fork_def',
            'no_turned': 'no_fixed turn_then turn_all',
            'when_no_is': 'when_def fork_back no_turned turn_same then_same and_turn',
            'stop_is': 'stop_def body_is counting_run when_no_is fork_match turn_same then_same',
            'stop_flat': 'stop_is next_flat right_and then_assoc',
            'stop_turned': 'stop_flat fork_back turn_then turn_turn',
            'no_column': 'no_some turn_then turn_all',
            'start_stop_open': 'any_input_def stop_turned fork_match same_then turn_then turn_turn all_turned no_column and_all and_turn',
            'start_stop': 'start_stop_open fork_input fork_def',
            'rise_start': 'rise_def star_start less_then same_then',
            'rise_step': 'rise_def start_step then_assoc',
            'rise_less': 'rise_step star_more less_then rise_def',
            'rise_inside': 'rise_less inside_make inside_grow or_turn or_assoc',
            'rise_star': 'rise_inside star_grow star_inside',
            'rise_rounds': 'rise_star more_then inside_use or_turn or_assoc',
            'climbs_less': 'climbs_def rise_start rise_rounds less_then or_assoc or_turn',
            'climbs_start': 'climbs_def star_start more_then then_same',
            'climbs_step': 'climbs_def start_step then_assoc steps_less more_then',
            'climbs_turned': 'climbs_step turn_or turn_then',
            'climbs_inside': 'climbs_turned inside_make inside_grow or_turn or_assoc',
            'climbs_star': 'climbs_inside star_grow star_inside turn_star',
            'climbs_back': 'climbs_star more_then inside_use or_turn or_assoc',
            'climbs_steps': 'climbs_back turn_or turn_then turn_turn',
            'rise_climbs': 'rise_def climbs_start climbs_steps more_then or_assoc or_turn',
            'same_climb': 'rise_climbs climbs_less rise_def climbs_def or_turn',
            'input_left': 'any_input_def fork_left all_all and_all',
            'climb_all': 'loop_def same_climb start_stop input_left then_assoc then_same',
            'climb_one': 'climb_def only_then counting_one repeat_one',
            'climb_some': 'climb_def then_assoc repeat_some counting_some',
            'climb_fixed': 'climb_def then_assoc counting_fixed',
            'climb_out_fork_one': 'only_fork climb_one left_code_one same_only',
            'climb_out_one': 'climb_out_def only_then climb_out_fork_one seq_one',
            'climb_out_some': 'climb_out_def then_assoc seq_some pair_all climb_one left_code_one climb_some left_code_some and_same same_only same_then and_all',
            'climb_out_fixed': 'climb_out_def then_assoc fixed_fork climb_fixed left_code_fixed',
            'climb_out_run': 'climb_out_def seq_run left_code_fixed point_run climb_run left_run',
            'further_fork_one': 'only_fork climb_out_one silent_one same_only',
            'further_one': 'further_def only_then further_fork_one pev_one',
            'further_some': 'further_def then_assoc pev_some pair_all climb_out_one silent_one climb_out_some silent_some and_same same_only same_then and_all',
            'further_input': 'yields_def then_assoc input_after_map further_one further_some',
            'further_run': 'further_def pev_on climb_out_fixed point_run',
            'further_yields': 'further_input further_run climb_out_run fork_input climb_all then_assoc',
            'silent_two_one': 'silent_two_def only_then silent_one alone_one',
            'silent_two_some': 'silent_two_def then_assoc silent_some alone_some',
            'numbers_fork_one': 'only_fork silent_two_one further_one',
            'numbers_pair_one': 'numbers_pair_def only_then numbers_fork_one two_of_one',
            'numbers_pair_some': 'numbers_pair_def then_assoc two_of_some fork_sides_same silent_two_some further_some and_same',
            'numbers_one': 'numbers_def only_then numbers_pair_one union_of_one',
            'numbers_some': 'numbers_def then_assoc numbers_pair_some union_of_some',
            'silent_two_yields': 'silent_two_def then_assoc alone_yields then_same',
            'numbers_pair_yields': 'numbers_pair_def then_assoc two_yields then_or_right fork_left fork_right silent_two_some further_some and_all and_turn',
            'numbers_first': 'numbers_def then_assoc union_yields numbers_pair_yields then_or silent_two_yields further_yields',
            'star_last': 'star_open turn_star turn_or turn_then turn_turn turn_same',
            'numbers_yields': 'numbers_first star_last then_or_right then_same',
            'grow_not': 'map_not grow_one grow_some and_all and_turn',
            'numbers_not': 'map_not numbers_one numbers_some and_all and_turn',
            'grow_deep': 'solid_is grow_not then_assoc',
            'numbers_deep': 'solid_is numbers_not then_assoc',
            'grow_solid': 'grow_deep grow_yields then_or same_then solid_not or_same not_not',
            'grow_not_solid': 'grow_not grow_solid',
            'spoil_back': 'grow_not_solid turn_then or_same',
            'spoil_inside': 'spoil_back inside_make inside_grow or_turn or_assoc',
            'spoil_star': 'spoil_inside star_grow star_inside turn_star',
            'spoil_turned': 'spoil_star more_then inside_use or_turn or_assoc',
            'spoil_less': 'spoil_turned turn_or turn_then turn_turn',
            'spoil_more': 'star_start less_then same_then',
            'spoil': 'spoil_less spoil_more or_turn',
            'numbers_solid': 'numbers_deep numbers_yields spoil silent_not silent_solid then_assoc not_not',
            'numbers_comes': 'comes_solid over_only numbers_one numbers_solid numbers_yields and_all and_turn',
            'numbers_members': 'down_belongs numbers_comes then_assoc',
            'zero_first': 'star_start more_then then_same',
            'zero_next': 'equals_same more_then then_same',
            'numbers_zero': 'numbers_members zero_first zero_next or_assoc',
            'grow_comes': 'comes_solid over_only grow_one grow_solid grow_yields over_or',
            'solid_equals': 'solid_rows same_then',
            'grow_members': 'down_belongs then_assoc grow_comes then_or solid_equals',
            'set_equal': 'same_set_def or_and and_turn or_turn',
            'set_solid': 'same_set_def or_and and_turn or_turn and_assoc',
            'set_old': 'set_equal less_then equals_members',
            'set_new_less': 'grow_right',
            'set_new_more': 'set_solid less_then solid_rows equals_two',
            'set_new': 'set_new_less set_new_more or_assoc',
            'two_under': 'or_assoc or_turn or_same',
            'set_members': 'grow_members then_or_right set_old set_new two_under',
            'between_turn': 'turn_then turn_turn same_set_turn then_assoc',
            'between_less': 'set_members more_then then_assoc',
            'grow_back': 'grow_one back_part',
            'between_members': 'between_less grow_back or_assoc',
            'between_belongs': 'between_members between_turn turn_or turn_then turn_turn',
            'between_inside': 'between_belongs included_same inside_make inside_grow or_turn or_assoc',
            'between_turned': 'between_inside between_turn turn_or',
            'between_equals': 'between_inside between_turned equals_open over_and',
            'grow_modular': 'modular grow_some and_all and_turn',
            'grow_equal': 'grow_modular between_equals more_then or_assoc',
            'numbers_sides': 'numbers_comes solid_columns comes_stays',
            'numbers_set': 'solid_columns same_set_def solid_moves numbers_sides and_assoc and_turn',
            'numbers_next': 'star_more more_then then_assoc',
            'closed_a': 'grow_equal more_then',
            'closed_b': 'numbers_next less_then then_assoc',
            'closed_c': 'closed_a closed_b or_assoc then_assoc',
            'numbers_grow': 'numbers_members numbers_set closed_c',
        }),
    'sets/power': dict(constant='same', on=['sets/replacement'], about='''The power set, in the form that a program can give, and why no program gives the full one.

parts_of   from a set g to a program that lets out, for every program e, the set of g(i) for each i that e lets out
           So its members are the parts of g that a program can find in g, and only parts of g. Regular when g is
cut_of     from g to the part of g on which test ends, found by the program trace_of. It equals what separation gives (by_test)
judge      any program at all, which may or may not be meant to say of a program that it is a regular set
itself     here, the program that asks judge about itself, and lets out itself when judge ends (goal_is chooses it; it adds nothing new)
           judge_wrong says that judge ends on it exactly when it is not regular. So no program can answer for the person
person     from a set to its regular parts. asked ends on (g . x) when x is one of g: the answer comes from outside, by judge_wrong
power_out  what the process for the full power set lets out when it can ask the person: one level only, over the sets that programs are''', defs='''
        say_image  : say_image = then(fork(left_code, image_code), pev)
        parts_pair : parts_pair = then(fork(say_image, identity), both)
        parts_code : parts_code = then(fork(parts_pair, pev_code), seq)
        parts_of   : parts_of = then(fork(parts_code, same), pev)
        part_out   : part_out = then(any_input, image_of)
        ran        : ran = then(fork(run_code, right_code), both)
        test_first : test_first = then(fork(left_code, test), seq)
        test_beside : test_beside = then(fork(test_first, right_code), both)
        checked    : checked = then(fork(test_beside, right_code), seq)
        tracing    : tracing = then(fork(ran, checked), seq)
        trace_of   : trace_of = then(fork(tracing, same), pev)
        cut_of     : cut_of = then(fork(same, trace_of), image_of)
        run_passes : run_passes = then(run, passes)
        good_input : good_input = and(any_input, turn(run_passes))
        judged     : judged = then(computes(judge), all)
        ask_first  : ask_first = then(fork(left_code, judge), seq)
        ask_beside : ask_beside = then(fork(ask_first, left_code), both)
        judging    : judging = then(fork(ask_beside, right_code), seq)
        own_self   : own_self = then(and(comes, same), all)
        person     : person = and(turn(included), turn(solid))
        power_out  : power_out = then(any_input, and(right, then(asked, all)))''', axioms='''
        judge_one   : only(judge) = judge
        judge_some  : then(judge, all) = all
        judge_fixed : then(all, judge) = judge
        goal_is     : goal = judging
        asked_is    : then(asked, all) = then(and(then(left, person), right), all)''', goals='''
        image_code_said  : then(fork(image_code, same), left) = image_code
        say_image_fork_one : only(fork(left_code, image_code)) = fork(left_code, image_code)
        say_image_one    : only(say_image) = say_image
        say_image_some   : then(say_image, all) = all
        say_image_fixed  : then(all, say_image) = say_image
        say_image_run    : computes(say_image) = image_code
        parts_pair_fork_one : only(fork(say_image, identity)) = fork(say_image, identity)
        parts_pair_one   : only(parts_pair) = parts_pair
        parts_pair_some  : then(parts_pair, all) = all
        parts_pair_fixed : then(all, parts_pair) = parts_pair
        parts_pair_run   : computes(parts_pair) = fork(image_code, same)
        parts_code_fork_one : only(fork(parts_pair, pev_code)) = fork(parts_pair, pev_code)
        parts_code_one   : only(parts_code) = parts_code
        parts_code_some  : then(parts_code, all) = all
        parts_code_fixed : then(all, parts_code) = parts_code
        parts_code_run   : computes(parts_code) = image_of
        parts_of_fork_one : only(fork(parts_code, same)) = fork(parts_code, same)
        parts_of_one     : only(parts_of) = parts_of
        parts_of_some    : then(parts_of, all) = all
        parts_of_input   : then(parts_of, yields) = then(fork(parts_of, all), run)
        parts_of_run     : then(fork(parts_of, all), run) = then(any_input, computes(parts_code))
        parts_of_yields  : then(parts_of, yields) = part_out
        parts_of_not     : then(parts_of, not(Y)) = not(then(parts_of, Y))
        parts_of_deep    : then(parts_of, solid) = not(then(then(parts_of, yields), not(solid)))
        fork_grow        : or(fork(X, Y), fork(X, all)) = fork(X, all)
        found_less       : or(then(any_input, fork(left, then(right, yields))), any_input) = any_input
        found_is         : then(any_input, fork(left, then(right, yields))) = fork(same, then(all, yields))
        part_yields      : then(part_out, yields) = then(fork(same, then(all, yields)), run)
        parts_lower      : or(then(part_out, yields), yields) = yields
        part_spoils      : or(then(part_out, not(solid)), not(solid)) = not(solid)
        parts_bad        : then(parts_of, not(solid)) = then(part_out, not(solid))
        parts_good       : then(parts_of, solid) = not(then(part_out, not(solid)))
        parts_regular    : or(solid, then(parts_of, solid)) = then(parts_of, solid)
        parts_comes      : then(parts_of, turn(comes)) = and(then(parts_of, solid), part_out)
        parts_down       : and(solid, then(parts_of, turn(comes))) = and(solid, part_out)
        parts_members    : and(solid, then(parts_of, turn(belongs))) = then(and(solid, part_out), equals)
        comes_yields     : or(turn(comes), yields) = yields
        part_through     : or(then(and(solid, part_out), turn(comes)), and(solid, then(part_out, yields))) = and(solid, then(part_out, yields))
        part_down_a      : or(and(solid, then(part_out, yields)), and(solid, yields)) = and(solid, yields)
        part_down        : or(then(and(solid, part_out), turn(comes)), turn(comes)) = turn(comes)
        part_members     : or(then(then(and(solid, part_out), equals), turn(belongs)), turn(belongs)) = turn(belongs)
        part_belongs     : or(then(belongs, turn(then(and(solid, part_out), equals))), belongs) = belongs
        part_inside      : or(turn(then(and(solid, part_out), equals)), included) = included
        part_within      : or(then(and(solid, part_out), equals), turn(included)) = turn(included)
        parts_within     : or(and(solid, then(parts_of, turn(belongs))), turn(included)) = turn(included)
        ran_fork_one     : only(fork(run_code, right_code)) = fork(run_code, right_code)
        ran_one          : only(ran) = ran
        ran_some         : then(ran, all) = all
        ran_fixed        : then(all, ran) = ran
        ran_run          : computes(ran) = fork(run, right)
        test_first_fork_one : only(fork(left_code, test)) = fork(left_code, test)
        test_first_one   : only(test_first) = test_first
        test_first_some  : then(test_first, all) = all
        test_first_fixed : then(all, test_first) = test_first
        test_first_run   : computes(test_first) = then(left, computes(test))
        test_beside_fork_one : only(fork(test_first, right_code)) = fork(test_first, right_code)
        test_beside_one  : only(test_beside) = test_beside
        test_beside_some : then(test_beside, all) = all
        test_beside_fixed : then(all, test_beside) = test_beside
        test_beside_run  : computes(test_beside) = fork(then(left, computes(test)), right)
        checked_fork_one : only(fork(test_beside, right_code)) = fork(test_beside, right_code)
        checked_one      : only(checked) = checked
        checked_some     : then(checked, all) = all
        checked_fixed    : then(all, checked) = checked
        checked_run      : computes(checked) = and(then(left, passes), right)
        tracing_fork_one : only(fork(ran, checked)) = fork(ran, checked)
        tracing_one      : only(tracing) = tracing
        tracing_some     : then(tracing, all) = all
        tracing_fixed    : then(all, tracing) = tracing
        tracing_run      : computes(tracing) = then(fork(run, right), and(then(left, passes), right))
        ran_one2         : only(fork(run, right)) = fork(run, right)
        left_pass        : then(fork(run, right), then(left, passes)) = and(then(right, all), then(run, passes))
        pass_all         : or(run_passes, then(run, all)) = then(run, all)
        tracing_first    : computes(tracing) = and(and(then(right, all), run_passes), and(then(run, all), right))
        drop_two         : and(and(then(Y, all), Z), and(or(Z, W), Y)) = and(Z, Y)
        tracing_is       : computes(tracing) = and(run_passes, right)
        run_passes_flat  : then(run_passes, all) = run_passes
        trace_of_fork_one : only(fork(tracing, same)) = fork(tracing, same)
        trace_of_one     : only(trace_of) = trace_of
        trace_of_some    : then(trace_of, all) = all
        trace_input      : then(trace_of, yields) = then(fork(trace_of, all), run)
        trace_run        : then(fork(trace_of, all), run) = then(any_input, computes(tracing))
        trace_yields     : then(trace_of, yields) = then(good_input, right)
        good_before      : or(good_input, turn(left)) = turn(left)
        good_back        : or(turn(good_input), left) = left
        good_right       : or(good_input, then(all, turn(right))) = then(all, turn(right))
        graph_a          : or(and(then(good_input, then(right, turn(right))), turn(left)), then(good_input, and(then(right, turn(right)), then(turn(good_input), turn(left))))) = then(good_input, and(then(right, turn(right)), then(turn(good_input), turn(left))))
        graph_b          : or(then(turn(good_input), turn(left)), then(left, turn(left))) = then(left, turn(left))
        graph_c          : or(and(then(right, turn(right)), then(turn(good_input), turn(left))), same) = same
        graph_d          : or(then(good_input, and(then(right, turn(right)), then(turn(good_input), turn(left)))), good_input) = good_input
        graph_less       : or(and(then(good_input, then(right, turn(right))), turn(left)), good_input) = good_input
        graph_e          : and(then(all, turn(right)), good_input) = good_input
        graph_f          : or(good_input, then(good_input, then(right, turn(right)))) = then(good_input, then(right, turn(right)))
        graph_more       : or(good_input, and(then(good_input, then(right, turn(right))), turn(left))) = and(then(good_input, then(right, turn(right))), turn(left))
        graph            : fork(same, then(good_input, right)) = good_input
        good_run         : then(good_input, run) = then(yields, keeps)
        cut_of_fork_one  : only(fork(same, trace_of)) = fork(same, trace_of)
        cut_of_one       : only(cut_of) = cut_of
        cut_of_some      : then(cut_of, all) = all
        cut_of_yields    : then(cut_of, yields) = then(yields, keeps)
        cut_of_not       : then(cut_of, not(Y)) = not(then(cut_of, Y))
        cut_of_deep      : then(cut_of, solid) = not(then(then(cut_of, yields), not(solid)))
        cut_solid        : then(cut_of, solid) = then(by_test, solid)
        cut_comes        : then(cut_of, turn(comes)) = then(by_test, turn(comes))
        cut_members      : then(cut_of, turn(belongs)) = then(by_test, turn(belongs))
        cut_to_members   : or(then(then(turn(cut_of), by_test), turn(belongs)), turn(belongs)) = turn(belongs)
        cut_to_belongs   : or(then(belongs, turn(then(turn(cut_of), by_test))), belongs) = belongs
        cut_to_inside    : or(turn(then(turn(cut_of), by_test)), included) = included
        cut_to_within    : or(then(turn(cut_of), by_test), turn(included)) = turn(included)
        test_to_members  : or(then(then(turn(by_test), cut_of), turn(belongs)), turn(belongs)) = turn(belongs)
        test_to_belongs  : or(then(belongs, turn(then(turn(by_test), cut_of))), belongs) = belongs
        test_to_inside   : or(turn(then(turn(by_test), cut_of)), included) = included
        test_to_within   : or(then(turn(by_test), cut_of), turn(included)) = turn(included)
        cut_both         : or(then(turn(cut_of), by_test), included) = included
        cut_equal        : or(then(turn(cut_of), by_test), equals) = equals
        cut_modular      : or(by_test, then(cut_of, then(turn(cut_of), by_test))) = then(cut_of, then(turn(cut_of), by_test))
        cut_is_test      : or(by_test, then(cut_of, equals)) = then(cut_of, equals)
        cut_input        : or(fork(same, trace_of), any_input) = any_input
        cut_part         : or(cut_of, part_out) = part_out
        cut_part_equals  : or(then(cut_of, equals), then(part_out, equals)) = then(part_out, equals)
        test_part        : or(by_test, then(part_out, equals)) = then(part_out, equals)
        test_parts       : or(and(solid, by_test), and(solid, then(parts_of, turn(belongs)))) = and(solid, then(parts_of, turn(belongs)))
        own_self_flat    : then(own_self, all) = own_self
        self_row         : and(then(and(comes, same), all), same) = and(comes, same)
        self_reach       : and(then(and(comes, same), all), and(comes, same)) = and(comes, same)
        self_split       : and(then(and(comes, same), all), then(same, and(comes, same))) = then(and(then(and(comes, same), all), same), and(comes, same))
        self_two         : then(and(comes, same), and(comes, same)) = and(comes, same)
        self_column      : and(same, turn(then(and(comes, same), all))) = and(comes, same)
        self_turn        : turn(and(comes, same)) = and(comes, same)
        self_down        : or(and(comes, same), turn(comes)) = turn(comes)
        self_grow        : or(and(comes, same), then(turn(comes), and(comes, same))) = then(turn(comes), and(comes, same))
        own_self_back    : or(own_self, then(turn(comes), own_self)) = then(turn(comes), own_self)
        own_self_low     : and(own_self, not(then(turn(comes), own_self))) = not(all)
        own_self_none    : own_self = not(all)
        ask_first_fork_one : only(fork(left_code, judge)) = fork(left_code, judge)
        ask_first_one    : only(ask_first) = ask_first
        ask_first_some   : then(ask_first, all) = all
        ask_first_fixed  : then(all, ask_first) = ask_first
        ask_first_run    : computes(ask_first) = then(left, computes(judge))
        ask_beside_fork_one : only(fork(ask_first, left_code)) = fork(ask_first, left_code)
        ask_beside_one   : only(ask_beside) = ask_beside
        ask_beside_some  : then(ask_beside, all) = all
        ask_beside_fixed : then(all, ask_beside) = ask_beside
        ask_beside_run   : computes(ask_beside) = fork(then(left, computes(judge)), left)
        judging_fork_one : only(fork(ask_beside, right_code)) = fork(ask_beside, right_code)
        judging_one      : only(judging) = judging
        judging_some     : then(judging, all) = all
        judging_fixed    : then(all, judging) = judging
        judging_run      : computes(judging) = and(then(left, judged), left)
        ask_input        : then(fork(itself, same), left) = itself
        judged_flat      : then(judged, all) = judged
        no_self          : and(comes, same) = not(all)
        no_self_down     : and(turn(comes), same) = not(all)
        ask_fork_one     : only(fork(itself, same)) = fork(itself, same)
        ask_judging      : then(fork(itself, same), computes(judging)) = and(then(itself, judged), itself)
        itself_ends      : computes(itself) = and(then(itself, judged), itself)
        itself_all       : then(itself, yields) = then(all, computes(itself))
        judged_same      : then(all, then(itself, judged)) = then(itself, judged)
        itself_over      : then(all, and(then(itself, judged), itself)) = and(then(itself, judged), itself)
        wrong_yields     : then(itself, yields) = and(then(itself, judged), itself)
        itself_not       : then(itself, not(Y)) = not(then(itself, Y))
        itself_deep      : then(itself, solid) = not(then(then(itself, yields), not(solid)))
        judged_rows      : and(then(itself, judged), then(Y, Z)) = then(and(then(itself, judged), Y), Z)
        itself_half      : or(not(then(itself, judged)), then(itself, solid)) = then(itself, solid)
        itself_comes     : then(itself, turn(comes)) = and(then(itself, and(solid, judged)), itself)
        itself_never     : and(then(itself, turn(comes)), itself) = not(all)
        itself_not_both  : and(then(itself, and(solid, judged)), itself) = not(all)
        both_flat        : then(then(itself, and(solid, judged)), all) = then(itself, and(solid, judged))
        both_rows        : and(then(itself, and(solid, judged)), then(Y, Z)) = then(and(then(itself, and(solid, judged)), Y), Z)
        both_none        : then(itself, and(solid, judged)) = not(all)
        both_apart       : and(then(itself, solid), then(itself, judged)) = not(all)
        judge_wrong      : then(itself, judged) = not(then(itself, solid))
        ask_modular      : or(and(then(and(then(left, person), right), all), right), then(and(then(left, person), right), then(turn(and(then(left, person), right)), right))) = then(and(then(left, person), right), then(turn(and(then(left, person), right)), right))
        ask_back         : or(then(turn(and(then(left, person), right)), right), then(turn(right), right)) = then(turn(right), right)
        right_back       : or(then(turn(right), right), same) = same
        ask_same         : or(then(turn(and(then(left, person), right)), right), same) = same
        ask_less         : or(and(then(and(then(left, person), right), all), right), and(then(left, person), right)) = and(then(left, person), right)
        ask_more         : or(and(then(left, person), right), and(then(and(then(left, person), right), all), right)) = and(then(and(then(left, person), right), all), right)
        person_row       : and(then(and(then(left, person), right), all), right) = and(then(left, person), right)
        fork_behind      : turn(fork(X, Y)) = and(then(left, turn(X)), then(right, turn(Y)))
        ask_turned       : turn(fork(turn(person), same)) = and(then(left, person), right)
        ask_input_is     : then(any_input, and(then(left, person), right)) = person
        power_is         : power_out = person
        within_two       : or(then(turn(included), turn(included)), turn(included)) = turn(included)
        equals_within    : or(equals, turn(included)) = turn(included)
        within_equals    : or(then(turn(included), equals), turn(included)) = turn(included)
        person_less      : or(person, turn(included)) = turn(included)
        person_equals    : or(then(person, equals), turn(included)) = turn(included)
        person_more      : or(person, then(person, equals)) = then(person, equals)
        person_solid     : or(person, turn(solid)) = turn(solid)
        power_less       : or(and(then(person, equals), turn(solid)), person) = person
        power_more       : or(person, and(then(person, equals), turn(solid))) = and(then(person, equals), turn(solid))
        power_members    : and(then(power_out, equals), turn(solid)) = and(turn(included), turn(solid))
        power_regular    : or(power_out, turn(solid)) = turn(solid)''', use_for={
            'image_code_said': 'fork_left same_some and_all',
            'say_image_fork_one': 'only_fork left_code_one image_code_one same_only',
            'say_image_one': 'say_image_def only_then say_image_fork_one pev_one',
            'say_image_some': 'say_image_def then_assoc pev_some pair_all left_code_one image_code_one left_code_some image_code_some and_same same_only same_then and_all',
            'say_image_fixed': 'say_image_def then_assoc fixed_fork left_code_fixed image_code_fixed',
            'say_image_run': 'say_image_def pev_run left_code_fixed point_run left_run image_code_said',
            'parts_pair_fork_one': 'only_fork say_image_one identity_one same_only',
            'parts_pair_one': 'parts_pair_def only_then parts_pair_fork_one both_one',
            'parts_pair_some': 'parts_pair_def then_assoc both_some pair_all say_image_one identity_one say_image_some identity_some and_same same_only same_then and_all',
            'parts_pair_fixed': 'parts_pair_def then_assoc fixed_fork say_image_fixed identity_fixed',
            'parts_pair_run': 'parts_pair_def both_run say_image_run identity_run',
            'parts_code_fork_one': 'only_fork parts_pair_one pev_code_one same_only',
            'parts_code_one': 'parts_code_def only_then parts_code_fork_one seq_one',
            'parts_code_some': 'parts_code_def then_assoc seq_some pair_all parts_pair_one pev_code_one parts_pair_some pev_code_some and_same same_only same_then and_all',
            'parts_code_fixed': 'parts_code_def then_assoc fixed_fork parts_pair_fixed pev_code_fixed',
            'parts_code_run': 'parts_code_def seq_run pev_code_fixed point_run parts_pair_run pev_code_run image_of_def',
            'parts_of_fork_one': 'only_fork parts_code_one same_only same_only',
            'parts_of_one': 'parts_of_def only_then parts_of_fork_one pev_one',
            'parts_of_some': 'parts_of_def then_assoc pev_some pair_all parts_code_one same_only parts_code_some same_some and_same same_only same_then and_all',
            'parts_of_input': 'yields_def then_assoc input_after_map parts_of_one parts_of_some',
            'parts_of_run': 'parts_of_def pev_on parts_code_fixed point_run any_input_def',
            'parts_of_yields': 'parts_of_input parts_of_run parts_code_run part_out_def',
            'parts_of_not': 'map_not parts_of_one parts_of_some and_all and_turn',
            'parts_of_deep': 'solid_is parts_of_not then_assoc',
            'fork_grow': 'fork_input fork_def less_then and_grow or_all',
            'found_less': 'any_input_def on_right_fork fork_grow or_all',
            'found_is': 'any_input_def on_right_fork',
            'part_yields': 'part_out_def then_assoc image_yields found_is',
            'parts_lower': 'part_yields yields_def found_less found_is less_then',
            'part_spoils': 'parts_lower solid_not less_then then_assoc',
            'parts_bad': 'solid_not then_assoc parts_of_yields',
            'parts_good': 'parts_bad parts_of_not not_not',
            'parts_regular': 'parts_good part_spoils not_less not_not or_turn',
            'parts_comes': 'comes_solid over_only parts_of_one parts_of_yields',
            'parts_down': 'parts_comes parts_regular and_assoc and_or',
            'parts_members': 'down_belongs then_assoc solid_rows parts_down',
            'comes_yields': 'comes_solid or_and and_turn or_turn',
            'part_through': 'solid_rows comes_yields more_then',
            'part_down_a': 'parts_lower and_grow over_or',
            'part_down': 'part_through part_down_a comes_solid or_assoc',
            'part_members': 'part_down then_assoc equals_members down_belongs less_then',
            'part_belongs': 'part_members  turn_or turn_then turn_turn',
            'part_inside': 'part_belongs included_same inside_make inside_grow or_turn or_assoc',
            'part_within': 'part_inside turn_or turn_turn',
            'parts_within': 'part_within parts_members',
            'ran_fork_one': 'only_fork run_code_one right_code_one same_only',
            'ran_one': 'ran_def only_then ran_fork_one both_one',
            'ran_some': 'ran_def then_assoc both_some pair_all run_code_one right_code_one run_code_some right_code_some and_same same_only same_then and_all',
            'ran_fixed': 'ran_def then_assoc fixed_fork run_code_fixed right_code_fixed',
            'ran_run': 'ran_def both_run run_code_run right_run',
            'test_first_fork_one': 'only_fork left_code_one test_one same_only',
            'test_first_one': 'test_first_def only_then test_first_fork_one seq_one',
            'test_first_some': 'test_first_def then_assoc seq_some pair_all left_code_one test_one left_code_some test_some and_same same_only same_then and_all',
            'test_first_fixed': 'test_first_def then_assoc fixed_fork left_code_fixed test_fixed',
            'test_first_run': 'test_first_def seq_run test_fixed point_run left_run',
            'test_beside_fork_one': 'only_fork test_first_one right_code_one same_only',
            'test_beside_one': 'test_beside_def only_then test_beside_fork_one both_one',
            'test_beside_some': 'test_beside_def then_assoc both_some pair_all test_first_one right_code_one test_first_some right_code_some and_same same_only same_then and_all',
            'test_beside_fixed': 'test_beside_def then_assoc fixed_fork test_first_fixed right_code_fixed',
            'test_beside_run': 'test_beside_def both_run test_first_run right_run',
            'checked_fork_one': 'only_fork test_beside_one right_code_one same_only',
            'checked_one': 'checked_def only_then checked_fork_one seq_one',
            'checked_some': 'checked_def then_assoc seq_some pair_all test_beside_one right_code_one test_beside_some right_code_some and_same same_only same_then and_all',
            'checked_fixed': 'checked_def then_assoc fixed_fork test_beside_fixed right_code_fixed',
            'checked_run': 'checked_def seq_run right_code_fixed point_run test_beside_run right_run fork_right passes_def then_assoc',
            'tracing_fork_one': 'only_fork ran_one checked_one same_only',
            'tracing_one': 'tracing_def only_then tracing_fork_one seq_one',
            'tracing_some': 'tracing_def then_assoc seq_some pair_all ran_one checked_one ran_some checked_some and_same same_only same_then and_all',
            'tracing_fixed': 'tracing_def then_assoc fixed_fork ran_fixed checked_fixed',
            'tracing_run': 'tracing_def seq_run checked_fixed point_run ran_run checked_run',
            'ran_one2': 'only_fork run_one right_one',
            'left_pass': 'fork_left rows and_turn then_assoc',
            'pass_all': 'run_passes_def more_then or_all or_turn',
            'tracing_first': 'tracing_run over_only ran_one2 left_pass fork_right run_passes_def',
            'drop_two': 'rows_reach and_or and_assoc and_turn',
            'tracing_is': 'tracing_first pass_all drop_two',
            'run_passes_flat': 'run_passes_def then_assoc passes_flat',
            'trace_of_fork_one': 'only_fork tracing_one same_only same_only',
            'trace_of_one': 'trace_of_def only_then trace_of_fork_one pev_one',
            'trace_of_some': 'trace_of_def then_assoc pev_some pair_all tracing_one same_only tracing_some same_some and_same same_only same_then and_all',
            'trace_input': 'yields_def then_assoc input_after_map trace_of_one trace_of_some',
            'trace_run': 'trace_of_def pev_on tracing_fixed point_run any_input_def',
            'trace_yields': 'trace_input trace_run tracing_is middle run_passes_flat good_input_def',
            'good_before': 'good_input_def any_input_def fork_part same_then or_and or_assoc and_turn or_turn',
            'good_back': 'good_before turn_or turn_turn',
            'good_right': 'good_input_def any_input_def fork_part_right or_and or_assoc and_turn or_turn',
            'graph_a': 'modular',
            'graph_b': 'good_back less_then',
            'graph_c': 'graph_b pair_once and_turn and_grow or_assoc',
            'graph_d': 'graph_c more_then then_same',
            'graph_less': 'graph_a graph_d or_assoc',
            'graph_e': 'good_right and_or and_turn',
            'graph_f': 'modular_turned graph_e turn_turn and_all and_turn then_assoc',
            'graph_more': 'graph_f good_before over_and',
            'graph': 'graph_less graph_more fork_def same_then then_assoc and_turn or_turn',
            'good_run': 'good_input_def middle run_passes_flat run_passes_def yields_def keeps_def over_only run_one then_same then_assoc and_turn',
            'cut_of_fork_one': 'only_fork trace_of_one same_only',
            'cut_of_one': 'cut_of_def only_then cut_of_fork_one image_of_one',
            'cut_of_some': 'cut_of_def then_assoc image_of_some fork_sides_same same_some trace_of_some and_same',
            'cut_of_yields': 'cut_of_def then_assoc image_yields on_right_fork trace_yields graph good_run',
            'cut_of_not': 'map_not cut_of_one cut_of_some and_all and_turn',
            'cut_of_deep': 'solid_is cut_of_not then_assoc',
            'cut_solid': 'cut_of_deep cut_of_yields by_test_solid',
            'cut_comes': 'comes_solid over_only cut_of_one cut_of_yields cut_solid by_test_comes',
            'cut_members': 'cut_comes down_belongs then_assoc',
            'cut_to_members': 'cut_members then_assoc back_part cut_of_one',
            'cut_to_belongs': 'cut_to_members  turn_or turn_then turn_turn',
            'cut_to_inside': 'cut_to_belongs included_same inside_make inside_grow or_turn or_assoc',
            'cut_to_within': 'cut_to_inside turn_or turn_turn',
            'test_to_members': 'cut_members then_assoc back_part by_test_one',
            'test_to_belongs': 'test_to_members  turn_or turn_then turn_turn',
            'test_to_inside': 'test_to_belongs included_same inside_make inside_grow or_turn or_assoc',
            'test_to_within': 'test_to_inside turn_or turn_turn',
            'cut_both': 'test_to_within turn_or turn_then turn_turn',
            'cut_equal': 'cut_both cut_to_within equals_open over_and',
            'cut_modular': 'modular cut_of_some and_all and_turn',
            'cut_is_test': 'cut_modular cut_equal more_then or_assoc',
            'cut_input': 'fork_grow any_input_def',
            'cut_part': 'cut_input cut_of_def part_out_def less_then',
            'cut_part_equals': 'cut_part less_then',
            'test_part': 'cut_is_test cut_part_equals or_assoc',
            'test_parts': 'test_part parts_members solid_rows over_or',
            'own_self_flat': 'own_self_def then_assoc all_all',
            'self_row': 'on_itself and_turn',
            'self_reach': 'rows_reach and_or and_turn',
            'self_split': 'rows',
            'self_two': 'self_row self_split self_reach same_then',
            'self_column': 'middle self_row then_same same_then',
            'self_turn': 'self_row self_column turn_and turn_same and_turn turn_turn',
            'self_down': 'self_turn turn_and or_and turn_same or_turn',
            'self_grow': 'self_two self_down less_then',
            'own_self_back': 'own_self_def self_grow less_then then_assoc',
            'own_self_low': 'own_self_back not_or no_both and_none and_assoc',
            'own_self_none': 'regular own_self_low all_none or_none',
            'ask_first_fork_one': 'only_fork left_code_one judge_one same_only',
            'ask_first_one': 'ask_first_def only_then ask_first_fork_one seq_one',
            'ask_first_some': 'ask_first_def then_assoc seq_some pair_all left_code_one judge_one left_code_some judge_some and_same same_only same_then and_all',
            'ask_first_fixed': 'ask_first_def then_assoc fixed_fork left_code_fixed judge_fixed',
            'ask_first_run': 'ask_first_def seq_run judge_fixed point_run left_run',
            'ask_beside_fork_one': 'only_fork ask_first_one left_code_one same_only',
            'ask_beside_one': 'ask_beside_def only_then ask_beside_fork_one both_one',
            'ask_beside_some': 'ask_beside_def then_assoc both_some pair_all ask_first_one left_code_one ask_first_some left_code_some and_same same_only same_then and_all',
            'ask_beside_fixed': 'ask_beside_def then_assoc fixed_fork ask_first_fixed left_code_fixed',
            'ask_beside_run': 'ask_beside_def both_run ask_first_run left_run',
            'judging_fork_one': 'only_fork ask_beside_one right_code_one same_only',
            'judging_one': 'judging_def only_then judging_fork_one seq_one',
            'judging_some': 'judging_def then_assoc seq_some pair_all ask_beside_one right_code_one ask_beside_some right_code_some and_same same_only same_then and_all',
            'judging_fixed': 'judging_def then_assoc fixed_fork ask_beside_fixed right_code_fixed',
            'judging_run': 'judging_def seq_run right_code_fixed point_run ask_beside_run right_run fork_right judged_def then_assoc',
            'ask_input': 'fork_left same_some and_all',
            'judged_flat': 'judged_def then_assoc all_all',
            'no_self': 'own_self_none own_self_def rows_reach or_none',
            'no_self_down': 'no_self turn_and turn_same turn_not turn_all',
            'ask_fork_one': 'only_fork itself_one same_only',
            'ask_judging': 'judging_run over_only ask_fork_one ask_input then_assoc',
            'itself_ends': 'recursion goal_is judging_fixed point_run ask_judging',
            'itself_all': 'fork_input yields_def then_assoc itself_fixed point_run',
            'judged_same': 'itself_fixed then_assoc',
            'itself_over': 'judged_same itself_fixed fixed_over',
            'wrong_yields': 'itself_all itself_ends itself_over',
            'itself_not': 'map_not itself_one itself_some and_all and_turn',
            'itself_deep': 'solid_is itself_not then_assoc',
            'judged_rows': 'judged_flat then_assoc rows',
            'itself_half': 'itself_deep wrong_yields judged_rows itself_not not_and not_not',
            'itself_comes': 'comes_solid over_only itself_one wrong_yields and_assoc',
            'itself_never': 'over_only itself_one then_same no_self_down then_none',
            'itself_not_both': 'itself_comes itself_never and_assoc and_same',
            'both_flat': 'then_assoc solid_rows judged_flat',
            'both_rows': 'both_flat rows',
            'both_none': 'both_rows itself_not_both itself_some and_all none_then',
            'both_apart': 'both_none over_only itself_one',
            'judge_wrong': 'itself_half both_apart cut_right cut_left or_none and_turn or_turn not_or not_not drop_first over_or',
            'ask_modular': 'modular and_all and_turn',
            'ask_back': 'turn_and or_and and_turn or_turn less_then',
            'right_back': 'right_one only_one',
            'ask_same': 'ask_back right_back or_assoc',
            'ask_less': 'ask_modular ask_same more_then then_same or_assoc',
            'ask_more': 'rows_reach or_and over_and and_turn or_turn',
            'person_row': 'ask_less ask_more or_turn',
            'fork_behind': 'fork_def turn_and turn_then turn_turn',
            'ask_turned': 'fork_behind turn_turn turn_same then_same',
            'ask_input_is': 'ask_turned any_input_def fork_match turn_turn turn_same same_then then_same and_all',
            'power_is': 'power_out_def asked_is person_row ask_input_is and_turn',
            'within_two': 'inside_twice included_same turn_then turn_or',
            'equals_within': 'equals_open or_and and_turn or_turn',
            'within_equals': 'equals_within within_two more_then or_assoc',
            'person_less': 'person_def or_and or_turn',
            'person_equals': 'person_less less_then within_equals or_assoc',
            'person_more': 'equals_same more_then then_same',
            'person_solid': 'person_def or_and and_turn or_turn',
            'power_less': 'person_equals and_less person_def',
            'power_more': 'person_more person_solid over_and',
            'power_members': 'power_is power_less power_more person_def or_turn',
            'power_regular': 'power_is person_solid',
        }),
})

# products of matrices. The rest of them is written by tools/bilinear.py
CASES.update({
    'algebra/group': dict(constant='zero', about='''Values that can be added: a commutative group. Nothing is said about products.''', axioms='''
        add_assoc  : add(add(X, Y), Z) = add(X, add(Y, Z))
        add_turn   : add(X, Y) = add(Y, X)
        add_zero   : add(X, zero) = X
        add_neg    : add(X, neg(X)) = zero''', goals='''
        zero_add   : add(zero, X) = X
        add_four   : add(add(X, Y), add(Z, W)) = add(add(X, Z), add(Y, W))
        neg_zero   : neg(zero) = zero
        neg_neg    : neg(neg(X)) = X
        neg_add    : neg(add(X, Y)) = add(neg(X), neg(Y))'''),
    'algebra/halving': dict(constant='zero', on=['algebra/group'], about='''Values that have a half.''', axioms='''
        halve_twice : add(halve(X), halve(X)) = X
        halve_add   : halve(add(X, Y)) = add(halve(X), halve(Y))''', goals='''
        halve_zero  : halve(zero) = zero
        halve_neg   : halve(neg(X)) = neg(halve(X))'''),
    'bilinear/tensor': dict(constant='zero', on=['algebra/halving'], about='''The tensor product: outer(X, Y) is linear in X and in Y, and that is all that is known about it.''', axioms='''
        outer_add  : outer(X, add(Y, Z)) = add(outer(X, Y), outer(X, Z))
        add_outer  : outer(add(X, Y), Z) = add(outer(X, Z), outer(Y, Z))''', goals='''
        outer_zero : outer(X, zero) = zero
        zero_outer : outer(zero, X) = zero
        outer_neg  : outer(X, neg(Y)) = neg(outer(X, Y))
        neg_outer  : outer(neg(X), Y) = neg(outer(X, Y))
        halve_outer : outer(halve(X), Y) = halve(outer(X, Y))
        outer_halve : outer(X, halve(Y)) = halve(outer(X, Y))'''),
    'bilinear/products': dict(constant='zero', on=['bilinear/tensor'], about='''The general theorem: what a list of products computes depends only on its sum in the tensor product.

at(A, X) is a linear map A, applied to X. mul is any product that is linear on both sides: it need not commute, nor be associative, nor have a one.
use_outer is the universal property of the tensor product: such a product is a linear map use from the tensor product. (If mul were not linear on both
sides there would be no such use.)

A list of products computes the sum of mul(at(A, Xr), at(B, Yr)). more says: one more product in front of a list with the sum T gives a list with
the sum outer(X, Y) + T. none is the empty list. So by one step for each product any list computes use(its sum, A, B), for all A and B and mul at once,
and two lists with the same sum compute the same.''', axioms='''
        at_add     : at(A, add(X, Y)) = add(at(A, X), at(A, Y))
        use_add    : use(add(S, T), A, B) = add(use(S, A, B), use(T, A, B))
        use_outer  : use(outer(X, Y), A, B) = mul(at(A, X), at(B, Y))''', goals='''
        none       : use(zero, A, B) = zero
        more       : add(mul(at(A, X), at(B, Y)), use(T, A, B)) = use(add(outer(X, Y), T), A, B)
        at_zero    : at(A, zero) = zero
        at_neg     : at(A, neg(X)) = neg(at(A, X))
        at_halve   : at(A, halve(X)) = halve(at(A, X))
        use_neg    : use(neg(T), A, B) = neg(use(T, A, B))
        use_halve  : use(halve(T), A, B) = halve(use(T, A, B))'''),
})

# --- numbers cut to n bits, and lenses
CASES['numbers/sizes'] = dict(constant='n_8', about='''Whole numbers cut to N bits, from what is true of remainders. The size N is a wire: 8, 16, 32 and 64 only come in at the end.

pow(N) is 2 to the N, and mod(X, pow(N)) is what is left of X, from 0 to pow(N) - 1: X cut to N bits, without a sign. wrap(N, X) is the same with a sign, in two's
complement: the one number from -half(N) to half(N) - 1 that differs from X by a multiple of pow(N). So it is mod after moving by half(N), and moving back.
The laws about remainders are assumed: three about sums, products and half the size, and two that say when a number already fits. They hold for every whole
number, also for a size below 0, where pow is 0 and so is mod by 0: tests/test_byssus.py tries them. They say add(N, N) and not add(N, K), because K below 0 would make
them false. The wrap defined here is the one of byssus for every size up to 65,536; above it byssus gives 0.''', axioms='''add_turn : add(X, Y) = add(Y, X)
mul_turn : mul(X, Y) = mul(Y, X)
add_none : add(X, n_0) = X
mul_one : mul(X, n_1) = X
mul_none : mul(X, n_0) = n_0
add_group : add(add(X, Y), Z) = add(X, add(Y, Z))
add_sub : add(X, sub(Y, Z)) = sub(add(X, Y), Z)
sub_self : sub(X, X) = n_0
sub_sub : sub(sub(X, Y), Z) = sub(X, add(Y, Z))
mul_sub : mul(sub(X, Y), Z) = sub(mul(X, Z), mul(Y, Z))
rem_add : mod(add(mod(X, pow(N)), Y), pow(N)) = mod(add(X, Y), pow(N))
rem_mul : mod(mul(mod(X, pow(N)), Y), pow(N)) = mod(mul(X, Y), pow(N))
rem_low : mod(mod(X, pow(add(N, N))), pow(N)) = mod(X, pow(N))
fits : wrap(add(N, N), wrap(N, X)) = wrap(N, X)
plain_fits : wrap(add(N, N), mod(X, pow(N))) = mod(X, pow(N))''', defs='''half : half(N) = pow(sub(N, n_1))
wrap : wrap(N, X) = sub(mod(add(X, half(N)), pow(N)), half(N))
n_16 : n_16 = add(n_8, n_8)
n_32 : n_32 = add(n_16, n_16)
n_64 : n_64 = add(n_32, n_32)
n_256 : n_256 = pow(n_8)
n_65536 : n_65536 = pow(n_16)
n_4294967296 : n_4294967296 = pow(n_32)
n_18446744073709551616 : n_18446744073709551616 = pow(n_64)''', goals='''sub_none : sub(X, n_0) = X
there_back : sub(add(X, Y), Y) = X
back_there : add(sub(X, Y), Y) = X
sub_past : add(sub(X, Y), Z) = sub(add(X, Z), Y)
minus : add(X, mul(sub(n_0, n_1), Y)) = sub(X, Y)
rem_twice : mod(mod(X, pow(N)), pow(N)) = mod(X, pow(N))
rem_add_r : mod(add(Y, mod(X, pow(N))), pow(N)) = mod(add(Y, X), pow(N))
rem_mul_r : mod(mul(Y, mod(X, pow(N))), pow(N)) = mod(mul(Y, X), pow(N))
rem_sub_r : mod(sub(Y, mod(X, pow(N))), pow(N)) = mod(sub(Y, X), pow(N))
rem_sub : mod(sub(mod(X, pow(N)), Y), pow(N)) = mod(sub(X, Y), pow(N))
rem_wrap : mod(wrap(N, X), pow(N)) = mod(X, pow(N))
wrap_rem : wrap(N, mod(X, pow(N))) = wrap(N, X)
rem_same_add : mod(add(wrap(N, X), Y), pow(N)) = mod(add(X, Y), pow(N))
rem_same_sub : mod(sub(wrap(N, X), Y), pow(N)) = mod(sub(X, Y), pow(N))
rem_same_mul : mod(mul(wrap(N, X), Y), pow(N)) = mod(mul(X, Y), pow(N))
rem_same_sub_r : mod(sub(Y, wrap(N, X)), pow(N)) = mod(sub(Y, X), pow(N))
cut_add : wrap(X, add(wrap(X, Y), Z)) = wrap(X, add(Y, Z))
cut_sub : wrap(X, sub(wrap(X, Y), Z)) = wrap(X, sub(Y, Z))
cut_mul : wrap(X, mul(wrap(X, Y), Z)) = wrap(X, mul(Y, Z))
cut_sub_r : wrap(X, sub(Y, wrap(X, Z))) = wrap(X, sub(Y, Z))
'''+'\n'.join(f'''plain_of_cut_{n} : mod(wrap(n_{n}, X), n_{2**n}) = mod(X, n_{2**n})
cut_of_plain_{n} : wrap(n_{n}, mod(X, n_{2**n})) = wrap(n_{n}, X)''' for n in (8, 16, 32, 64))+'\n'+'\n'.join(f'''plain_{n}_{2*n} : mod(mod(X, n_{4**n}), n_{2**n}) = mod(X, n_{2**n})
fits_{n}_{2*n} : wrap(n_{2*n}, wrap(n_{n}, X)) = wrap(n_{n}, X)
plain_fits_{n}_{2*n} : wrap(n_{2*n}, mod(X, n_{2**n})) = mod(X, n_{2**n})''' for n in (8, 16, 32)),
 use_for={**{'sub_none':'sub_self add_sub add_none sub_sub','there_back':'add_sub sub_self add_none','back_there':'add_turn add_sub sub_self add_none add_group','sub_past':'add_turn add_sub','minus':'mul_sub mul_one mul_none mul_turn add_sub add_none sub_none',
 'rem_twice':'rem_add add_none','rem_add_r':'rem_add add_turn','rem_mul_r':'rem_mul mul_turn','rem_sub_r':'minus rem_add_r rem_mul_r','rem_sub':'rem_add minus',
 'rem_wrap':'wrap_def rem_sub there_back','wrap_rem':'wrap_def rem_add','rem_same_add':'rem_add rem_wrap','rem_same_sub':'rem_sub rem_wrap','rem_same_mul':'rem_mul rem_wrap','rem_same_sub_r':'rem_sub_r rem_wrap',
 'cut_add':'wrap_rem rem_same_add','cut_sub':'wrap_rem rem_same_sub','cut_mul':'wrap_rem rem_same_mul','cut_sub_r':'wrap_rem rem_same_sub_r'},
 **{f'plain_of_cut_{n}':f'n_{2**n}_def rem_wrap' for n in (8,16,32,64)},**{f'cut_of_plain_{n}':f'n_{2**n}_def wrap_rem' for n in (8,16,32,64)},
 **{f'plain_{n}_{2*n}':f'n_{4**n}_def n_{2**n}_def n_{2*n}_def rem_low' for n in (8,16,32)},**{f'fits_{n}_{2*n}':f'n_{2*n}_def fits' for n in (8,16,32)},**{f'plain_fits_{n}_{2*n}':f'n_{2**n}_def n_{2*n}_def plain_fits' for n in (8,16,32)}})

CASES['numbers/cuts'] = dict(on=['numbers/sizes'], use='sub_none add_turn mul_turn add_none mul_one mul_none add_group add_sub sub_self sub_sub cut_add cut_sub cut_mul cut_sub_r plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64', constant='n_8', about='''Numbers cut to n bits: a few laws, and 175 rules that byssus takes on trust one by one, which follow from them.

wrap(N, X) is X cut to N bits, with a sign, and mod(X, 2^N) is X cut to N bits without one. The size N is a wire in most laws. Those about sums and
remainders are theorems of numbers/sizes; those about single bits are assumed. A theorem got_x is the rule x of byssus, with _ for the dots in names.''', axioms='''cut_and : wrap(X, band(wrap(X, Y), Z)) = wrap(X, band(Y, Z))
cut_or : wrap(X, bor(wrap(X, Y), Z)) = wrap(X, bor(Y, Z))
cut_xor : wrap(X, bxor(wrap(X, Y), Z)) = wrap(X, bxor(Y, Z))
and_turn : band(X, Y) = band(Y, X)
or_turn : bor(X, Y) = bor(Y, X)
xor_turn : bxor(X, Y) = bxor(Y, X)
and_self : band(X, X) = X
or_self : bor(X, X) = X
or_none : bor(X, n_0) = X
xor_none : bxor(X, n_0) = X''', defs='''x86_add64 : x86_add64(X, Y) = wrap(n_64, add(X, Y))
x86_leaq_sum : x86_leaq_sum(X, Y) = x86_add64(X, Y)
x86_low32 : x86_low32(X) = wrap(n_32, X)
x86_zero32 : x86_zero32(X) = mod(X, n_4294967296)
x86_movl : x86_movl(X, Y) = x86_zero32(x86_low32(X))
x86_low8 : x86_low8(X) = wrap(n_8, X)
x86_movsbq : x86_movsbq(X, Y) = x86_low8(X)
x86_movslq : x86_movslq(X, Y) = x86_low32(X)
x86_low16 : x86_low16(X) = wrap(n_16, X)
x86_movswq : x86_movswq(X, Y) = x86_low16(X)
x86_adc64 : x86_adc64(X, Y, Z) = x86_add64(x86_add64(X, Y), Z)
x86_add32 : x86_add32(X, Y) = wrap(n_32, add(X, Y))
x86_and : x86_and(X, Y) = band(X, Y)
x86_low64 : x86_low64(X) = wrap(n_64, X)
x86_sub64 : x86_sub64(X, Y) = wrap(n_64, sub(X, Y))
x86_blsi64 : x86_blsi64(X) = x86_and(x86_low64(X), x86_sub64(n_0, x86_low64(X)))
x86_blsr64 : x86_blsr64(X) = x86_and(x86_low64(X), x86_sub64(x86_low64(X), n_1))
x86_mul32 : x86_mul32(X, Y) = wrap(n_32, mul(X, Y))
x86_mul64 : x86_mul64(X, Y) = wrap(n_64, mul(X, Y))
x86_mulu32 : x86_mulu32(X, Y) = x86_mul64(x86_zero32(X), x86_zero32(Y))
x86_or : x86_or(X, Y) = bor(X, Y)
x86_put16 : x86_put16(X, Y) = add(sub(X, mod(X, n_65536)), mod(Y, n_65536))
x86_put8 : x86_put8(X, Y) = add(sub(X, mod(X, n_256)), mod(Y, n_256))
x86_sbb64 : x86_sbb64(X, Y, Z) = x86_sub64(x86_sub64(X, Y), Z)
x86_sub32 : x86_sub32(X, Y) = wrap(n_32, sub(X, Y))
x86_xor : x86_xor(X, Y) = bxor(X, Y)
x86_zero16 : x86_zero16(X) = mod(X, n_65536)
x86_zero8 : x86_zero8(X) = mod(X, n_256)''', goals='''got_lea_sum : x86_add64(X, Y) = x86_leaq_sum(X, Y)
got_adc_after_add : x86_adc64(x86_add64(X, Y), n_0, Z) = x86_adc64(X, Y, Z)
got_add_after_adc_l : x86_add64(x86_adc64(X, n_0, Y), Z) = x86_adc64(X, Z, Y)
got_add_after_adc_r : x86_add64(X, x86_adc64(Y, n_0, Z)) = x86_adc64(X, Y, Z)
got_sbb_after_sub : x86_sbb64(x86_sub64(X, Y), n_0, Z) = x86_sbb64(X, Y, Z)
got_sub_after_sbb : x86_sub64(x86_sbb64(X, n_0, Y), Z) = x86_sbb64(X, Z, Y)
got_adc_0 : x86_adc64(X, Y, n_0) = x86_add64(X, Y)
got_sbb_0 : x86_sbb64(X, Y, n_0) = x86_sub64(X, Y)
got_low_adc : x86_low64(x86_adc64(X, Y, Z)) = x86_adc64(X, Y, Z)
got_low_sbb : x86_low64(x86_sbb64(X, Y, Z)) = x86_sbb64(X, Y, Z)
got_adc_low_l : x86_adc64(x86_low64(X), Y, Z) = x86_adc64(X, Y, Z)
got_adc_low_r : x86_adc64(X, x86_low64(Y), Z) = x86_adc64(X, Y, Z)
got_sbb_low_l : x86_sbb64(x86_low64(X), Y, Z) = x86_sbb64(X, Y, Z)
got_sbb_low_r : x86_sbb64(X, x86_low64(Y), Z) = x86_sbb64(X, Y, Z)
got_mul_one_l : x86_mul64(n_1, X) = x86_low64(X)
got_mul_one_r : x86_mul64(X, n_1) = x86_low64(X)
got_add_zero_l : x86_add64(n_0, X) = x86_low64(X)
got_add_zero_r : x86_add64(X, n_0) = x86_low64(X)
got_sub_zero : x86_sub64(X, n_0) = x86_low64(X)
got_mul_comm : x86_mul64(Y, X) = x86_mul64(X, Y)
got_sum64_assoc : x86_add64(x86_add64(X, Y), Z) = x86_add64(X, x86_add64(Y, Z))
got_sum64_comm : x86_add64(Y, X) = x86_add64(X, Y)
got_mulu_comm : x86_mulu32(Y, X) = x86_mulu32(X, Y)
got_add_wide : x86_add32(X, Y) = x86_low32(x86_add64(X, Y))
got_sub_wide : x86_sub32(X, Y) = x86_low32(x86_sub64(X, Y))
got_mul_wide : x86_mul32(X, Y) = x86_low32(x86_mul64(X, Y))
got_blsr_sub_l : x86_and(x86_low64(X), x86_sub64(X, n_1)) = x86_blsr64(X)
got_blsr_sub_r : x86_and(x86_sub64(X, n_1), x86_low64(X)) = x86_blsr64(X)
got_blsi_sub_l : x86_and(x86_low64(X), x86_sub64(n_0, X)) = x86_blsi64(X)
got_blsi_sub_r : x86_and(x86_sub64(n_0, X), x86_low64(X)) = x86_blsi64(X)
got_low_and_low_l : x86_low32(x86_and(x86_low32(X), Y)) = x86_low32(x86_and(X, Y))
got_zero_and_low_l : x86_zero32(x86_and(x86_low32(X), Y)) = x86_zero32(x86_and(X, Y))
got_low_and_zero_l : x86_low32(x86_and(x86_zero32(X), Y)) = x86_low32(x86_and(X, Y))
got_zero_and_zero_l : x86_zero32(x86_and(x86_zero32(X), Y)) = x86_zero32(x86_and(X, Y))
got_low_and_low_r : x86_low32(x86_and(X, x86_low32(Y))) = x86_low32(x86_and(X, Y))
got_zero_and_low_r : x86_zero32(x86_and(X, x86_low32(Y))) = x86_zero32(x86_and(X, Y))
got_low_and_zero_r : x86_low32(x86_and(X, x86_zero32(Y))) = x86_low32(x86_and(X, Y))
got_zero_and_zero_r : x86_zero32(x86_and(X, x86_zero32(Y))) = x86_zero32(x86_and(X, Y))
got_low_or_low_l : x86_low32(x86_or(x86_low32(X), Y)) = x86_low32(x86_or(X, Y))
got_zero_or_low_l : x86_zero32(x86_or(x86_low32(X), Y)) = x86_zero32(x86_or(X, Y))
got_low_or_low_r : x86_low32(x86_or(X, x86_low32(Y))) = x86_low32(x86_or(X, Y))
got_zero_or_low_r : x86_zero32(x86_or(X, x86_low32(Y))) = x86_zero32(x86_or(X, Y))
got_low_or_zero_l : x86_low32(x86_or(x86_zero32(X), Y)) = x86_low32(x86_or(X, Y))
got_zero_or_zero_l : x86_zero32(x86_or(x86_zero32(X), Y)) = x86_zero32(x86_or(X, Y))
got_low_or_zero_r : x86_low32(x86_or(X, x86_zero32(Y))) = x86_low32(x86_or(X, Y))
got_zero_or_zero_r : x86_zero32(x86_or(X, x86_zero32(Y))) = x86_zero32(x86_or(X, Y))
got_low_xor_low_l : x86_low32(x86_xor(x86_low32(X), Y)) = x86_low32(x86_xor(X, Y))
got_zero_xor_low_l : x86_zero32(x86_xor(x86_low32(X), Y)) = x86_zero32(x86_xor(X, Y))
got_low_xor_zero_l : x86_low32(x86_xor(x86_zero32(X), Y)) = x86_low32(x86_xor(X, Y))
got_zero_xor_zero_l : x86_zero32(x86_xor(x86_zero32(X), Y)) = x86_zero32(x86_xor(X, Y))
got_low_xor_low_r : x86_low32(x86_xor(X, x86_low32(Y))) = x86_low32(x86_xor(X, Y))
got_zero_xor_low_r : x86_zero32(x86_xor(X, x86_low32(Y))) = x86_zero32(x86_xor(X, Y))
got_low_xor_zero_r : x86_low32(x86_xor(X, x86_zero32(Y))) = x86_low32(x86_xor(X, Y))
got_zero_xor_zero_r : x86_zero32(x86_xor(X, x86_zero32(Y))) = x86_zero32(x86_xor(X, Y))
got_xor_zero_low : x86_xor(x86_low64(X), n_0) = x86_low64(X)
got_and_same : x86_and(x86_low64(X), x86_low64(X)) = x86_low64(X)
got_and_same8 : x86_and(x86_low8(X), x86_low8(X)) = x86_low8(X)
got_and_same16 : x86_and(x86_low16(X), x86_low16(X)) = x86_low16(X)
got_and_same32 : x86_and(x86_low32(X), x86_low32(X)) = x86_low32(X)
got_and_same_zero8 : x86_and(x86_zero8(X), x86_zero8(X)) = x86_zero8(X)
got_and_same_zero16 : x86_and(x86_zero16(X), x86_zero16(X)) = x86_zero16(X)
got_and_same_zero32 : x86_and(x86_zero32(X), x86_zero32(X)) = x86_zero32(X)
got_or_same : x86_or(x86_low64(X), x86_low64(X)) = x86_low64(X)
got_or_zero_r : x86_or(x86_low64(X), n_0) = x86_low64(X)
got_or_zero_l : x86_or(n_0, x86_low64(X)) = x86_low64(X)
got_low_low : x86_low64(x86_low64(X)) = x86_low64(X)
got_low_add : x86_low64(x86_add64(X, Y)) = x86_add64(X, Y)
got_low_sub : x86_low64(x86_sub64(X, Y)) = x86_sub64(X, Y)
got_low_mul : x86_low64(x86_mul64(X, Y)) = x86_mul64(X, Y)
got_mul_low_l : x86_mul64(x86_low64(X), Y) = x86_mul64(X, Y)
got_mul_low_r : x86_mul64(X, x86_low64(Y)) = x86_mul64(X, Y)
got_add_low_l : x86_add64(x86_low64(X), Y) = x86_add64(X, Y)
got_add_low_r : x86_add64(X, x86_low64(Y)) = x86_add64(X, Y)
got_sub_low_l : x86_sub64(x86_low64(X), Y) = x86_sub64(X, Y)
got_sub_low_r : x86_sub64(X, x86_low64(Y)) = x86_sub64(X, Y)
got_low8_low64 : x86_low8(x86_low64(X)) = x86_low8(X)
got_low64_low8 : x86_low64(x86_low8(X)) = x86_low8(X)
got_low64_zero8 : x86_low64(x86_zero8(X)) = x86_zero8(X)
got_zero8_low64 : x86_zero8(x86_low64(X)) = x86_zero8(X)
got_low8_low8 : x86_low8(x86_low8(X)) = x86_low8(X)
got_low8_zero8 : x86_low8(x86_zero8(X)) = x86_low8(X)
got_zero8_low8 : x86_zero8(x86_low8(X)) = x86_zero8(X)
got_zero8_zero8 : x86_zero8(x86_zero8(X)) = x86_zero8(X)
got_low8_low16 : x86_low8(x86_low16(X)) = x86_low8(X)
got_low8_zero16 : x86_low8(x86_zero16(X)) = x86_low8(X)
got_zero8_low16 : x86_zero8(x86_low16(X)) = x86_zero8(X)
got_zero8_zero16 : x86_zero8(x86_zero16(X)) = x86_zero8(X)
got_low8_low32 : x86_low8(x86_low32(X)) = x86_low8(X)
got_low8_zero32 : x86_low8(x86_zero32(X)) = x86_low8(X)
got_zero8_low32 : x86_zero8(x86_low32(X)) = x86_zero8(X)
got_zero8_zero32 : x86_zero8(x86_zero32(X)) = x86_zero8(X)
got_low16_low64 : x86_low16(x86_low64(X)) = x86_low16(X)
got_low64_low16 : x86_low64(x86_low16(X)) = x86_low16(X)
got_low64_zero16 : x86_low64(x86_zero16(X)) = x86_zero16(X)
got_zero16_low64 : x86_zero16(x86_low64(X)) = x86_zero16(X)
got_low16_low8 : x86_low16(x86_low8(X)) = x86_low8(X)
got_low16_zero8 : x86_low16(x86_zero8(X)) = x86_zero8(X)
got_low16_low16 : x86_low16(x86_low16(X)) = x86_low16(X)
got_low16_zero16 : x86_low16(x86_zero16(X)) = x86_low16(X)
got_zero16_low16 : x86_zero16(x86_low16(X)) = x86_zero16(X)
got_zero16_zero16 : x86_zero16(x86_zero16(X)) = x86_zero16(X)
got_low16_low32 : x86_low16(x86_low32(X)) = x86_low16(X)
got_low16_zero32 : x86_low16(x86_zero32(X)) = x86_low16(X)
got_zero16_low32 : x86_zero16(x86_low32(X)) = x86_zero16(X)
got_zero16_zero32 : x86_zero16(x86_zero32(X)) = x86_zero16(X)
got_low32_low64 : x86_low32(x86_low64(X)) = x86_low32(X)
got_low64_low32 : x86_low64(x86_low32(X)) = x86_low32(X)
got_low64_zero32 : x86_low64(x86_zero32(X)) = x86_zero32(X)
got_zero32_low64 : x86_zero32(x86_low64(X)) = x86_zero32(X)
got_low32_low8 : x86_low32(x86_low8(X)) = x86_low8(X)
got_low32_zero8 : x86_low32(x86_zero8(X)) = x86_zero8(X)
got_low32_low16 : x86_low32(x86_low16(X)) = x86_low16(X)
got_low32_zero16 : x86_low32(x86_zero16(X)) = x86_zero16(X)
got_low32_low32 : x86_low32(x86_low32(X)) = x86_low32(X)
got_low32_zero32 : x86_low32(x86_zero32(X)) = x86_low32(X)
got_zero32_low32 : x86_zero32(x86_low32(X)) = x86_zero32(X)
got_zero32_zero32 : x86_zero32(x86_zero32(X)) = x86_zero32(X)
got_low32_add32 : x86_low32(x86_add32(X, Y)) = x86_add32(X, Y)
got_low32_sub32 : x86_low32(x86_sub32(X, Y)) = x86_sub32(X, Y)
got_low32_mul32 : x86_low32(x86_mul32(X, Y)) = x86_mul32(X, Y)
got_add32_low_l : x86_add32(x86_low32(X), Y) = x86_add32(X, Y)
got_add32_low_r : x86_add32(X, x86_low32(Y)) = x86_add32(X, Y)
got_add32_zero_l : x86_add32(x86_zero32(X), Y) = x86_add32(X, Y)
got_add32_zero_r : x86_add32(X, x86_zero32(Y)) = x86_add32(X, Y)
got_sub32_low_l : x86_sub32(x86_low32(X), Y) = x86_sub32(X, Y)
got_sub32_low_r : x86_sub32(X, x86_low32(Y)) = x86_sub32(X, Y)
got_sub32_zero_l : x86_sub32(x86_zero32(X), Y) = x86_sub32(X, Y)
got_sub32_zero_r : x86_sub32(X, x86_zero32(Y)) = x86_sub32(X, Y)
got_mul32_low_l : x86_mul32(x86_low32(X), Y) = x86_mul32(X, Y)
got_mul32_low_r : x86_mul32(X, x86_low32(Y)) = x86_mul32(X, Y)
got_mul32_zero_l : x86_mul32(x86_zero32(X), Y) = x86_mul32(X, Y)
got_mul32_zero_r : x86_mul32(X, x86_zero32(Y)) = x86_mul32(X, Y)
got_put8_low : x86_put8(X, x86_low8(Y)) = x86_put8(X, Y)
got_put8_zero : x86_put8(X, x86_zero8(Y)) = x86_put8(X, Y)
got_low8_put8 : x86_low8(x86_put8(X, Y)) = x86_low8(Y)
got_zero8_put8 : x86_zero8(x86_put8(X, Y)) = x86_zero8(Y)
got_put16_low : x86_put16(X, x86_low16(Y)) = x86_put16(X, Y)
got_put16_zero : x86_put16(X, x86_zero16(Y)) = x86_put16(X, Y)
got_low8_put16 : x86_low8(x86_put16(X, Y)) = x86_low8(Y)
got_zero8_put16 : x86_zero8(x86_put16(X, Y)) = x86_zero8(Y)
got_low16_put16 : x86_low16(x86_put16(X, Y)) = x86_low16(Y)
got_zero16_put16 : x86_zero16(x86_put16(X, Y)) = x86_zero16(Y)
got_low_add64_low_l : x86_low32(x86_add64(x86_low32(X), Y)) = x86_low32(x86_add64(X, Y))
got_zero_add64_low_l : x86_zero32(x86_add64(x86_low32(X), Y)) = x86_zero32(x86_add64(X, Y))
got_low_add64_zero_l : x86_low32(x86_add64(x86_zero32(X), Y)) = x86_low32(x86_add64(X, Y))
got_zero_add64_zero_l : x86_zero32(x86_add64(x86_zero32(X), Y)) = x86_zero32(x86_add64(X, Y))
got_low_add64_low_r : x86_low32(x86_add64(X, x86_low32(Y))) = x86_low32(x86_add64(X, Y))
got_zero_add64_low_r : x86_zero32(x86_add64(X, x86_low32(Y))) = x86_zero32(x86_add64(X, Y))
got_low_add64_zero_r : x86_low32(x86_add64(X, x86_zero32(Y))) = x86_low32(x86_add64(X, Y))
got_zero_add64_zero_r : x86_zero32(x86_add64(X, x86_zero32(Y))) = x86_zero32(x86_add64(X, Y))
got_low_sub64_low_l : x86_low32(x86_sub64(x86_low32(X), Y)) = x86_low32(x86_sub64(X, Y))
got_zero_sub64_low_l : x86_zero32(x86_sub64(x86_low32(X), Y)) = x86_zero32(x86_sub64(X, Y))
got_low_sub64_zero_l : x86_low32(x86_sub64(x86_zero32(X), Y)) = x86_low32(x86_sub64(X, Y))
got_zero_sub64_zero_l : x86_zero32(x86_sub64(x86_zero32(X), Y)) = x86_zero32(x86_sub64(X, Y))
got_low_sub64_low_r : x86_low32(x86_sub64(X, x86_low32(Y))) = x86_low32(x86_sub64(X, Y))
got_zero_sub64_low_r : x86_zero32(x86_sub64(X, x86_low32(Y))) = x86_zero32(x86_sub64(X, Y))
got_low_sub64_zero_r : x86_low32(x86_sub64(X, x86_zero32(Y))) = x86_low32(x86_sub64(X, Y))
got_zero_sub64_zero_r : x86_zero32(x86_sub64(X, x86_zero32(Y))) = x86_zero32(x86_sub64(X, Y))
got_low_mul64_low_l : x86_low32(x86_mul64(x86_low32(X), Y)) = x86_low32(x86_mul64(X, Y))
got_zero_mul64_low_l : x86_zero32(x86_mul64(x86_low32(X), Y)) = x86_zero32(x86_mul64(X, Y))
got_low_mul64_zero_l : x86_low32(x86_mul64(x86_zero32(X), Y)) = x86_low32(x86_mul64(X, Y))
got_zero_mul64_zero_l : x86_zero32(x86_mul64(x86_zero32(X), Y)) = x86_zero32(x86_mul64(X, Y))
got_low_mul64_low_r : x86_low32(x86_mul64(X, x86_low32(Y))) = x86_low32(x86_mul64(X, Y))
got_zero_mul64_low_r : x86_zero32(x86_mul64(X, x86_low32(Y))) = x86_zero32(x86_mul64(X, Y))
got_low_mul64_zero_r : x86_low32(x86_mul64(X, x86_zero32(Y))) = x86_low32(x86_mul64(X, Y))
got_zero_mul64_zero_r : x86_zero32(x86_mul64(X, x86_zero32(Y))) = x86_zero32(x86_mul64(X, Y))
got_pick_low8 : x86_low8(X) = x86_movsbq(X, X)
got_pick_low16 : x86_low16(X) = x86_movswq(X, X)
got_pick_low32 : x86_low32(X) = x86_movslq(X, X)
got_pick_zero32 : x86_zero32(X) = x86_movl(X, X)
got_mulu_low_l : x86_mulu32(x86_low32(X), Y) = x86_mulu32(X, Y)
got_mulu_low_r : x86_mulu32(X, x86_low32(Y)) = x86_mulu32(X, Y)
got_mulu_zero_l : x86_mulu32(x86_zero32(X), Y) = x86_mulu32(X, Y)
got_mulu_zero_r : x86_mulu32(X, x86_zero32(Y)) = x86_mulu32(X, Y)
got_low_mulu : x86_low64(x86_mulu32(X, Y)) = x86_mulu32(X, Y)''', use_for={'got_lea_sum': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_leaq_sum_def', 'got_adc_after_add': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_adc64_def', 'got_add_after_adc_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_adc64_def', 'got_add_after_adc_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_adc64_def', 'got_sbb_after_sub': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_sub64_def x86_sbb64_def', 'got_sub_after_sbb': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_sub64_def x86_sbb64_def', 'got_adc_0': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_adc64_def', 'got_sbb_0': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_sub64_def x86_sbb64_def', 'got_low_adc': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_adc64_def x86_low64_def', 'got_low_sbb': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_sub64_def x86_sbb64_def', 'got_adc_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_adc64_def x86_low64_def', 'got_adc_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_adc64_def x86_low64_def', 'got_sbb_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_sub64_def x86_sbb64_def', 'got_sbb_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_sub64_def x86_sbb64_def', 'got_mul_one_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_mul64_def', 'got_mul_one_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_mul64_def', 'got_add_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_low64_def', 'got_add_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_low64_def', 'got_sub_zero': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_sub64_def', 'got_mul_comm': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_mul64_def', 'got_sum64_assoc': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def', 'got_sum64_comm': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def', 'got_mulu_comm': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_mul64_def x86_mulu32_def', 'got_add_wide': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_low32_def x86_add32_def', 'got_sub_wide': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_sub64_def x86_sub32_def', 'got_mul_wide': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_mul32_def x86_mul64_def', 'got_blsr_sub_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_and_def x86_low64_def x86_sub64_def x86_blsr64_def', 'got_blsr_sub_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_and_def x86_low64_def x86_sub64_def x86_blsr64_def', 'got_blsi_sub_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_and_def x86_low64_def x86_sub64_def x86_blsi64_def', 'got_blsi_sub_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_and_def x86_low64_def x86_sub64_def x86_blsi64_def', 'got_low_and_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_and_def', 'got_zero_and_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_and_def', 'got_low_and_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_and_def', 'got_zero_and_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_and_def', 'got_low_and_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_and_def', 'got_zero_and_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_and_def', 'got_low_and_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_and_def', 'got_zero_and_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_and_def', 'got_low_or_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_or_def', 'got_zero_or_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_or_def', 'got_low_or_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_or_def', 'got_zero_or_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_or_def', 'got_low_or_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_or_def', 'got_zero_or_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_or_def', 'got_low_or_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_or_def', 'got_zero_or_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_or_def', 'got_low_xor_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_xor_def', 'got_zero_xor_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_xor_def', 'got_low_xor_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_xor_def', 'got_zero_xor_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_xor_def', 'got_low_xor_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_xor_def', 'got_zero_xor_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_xor_def', 'got_low_xor_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_xor_def', 'got_zero_xor_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_xor_def', 'got_xor_zero_low': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_xor_def', 'got_and_same': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_and_def x86_low64_def', 'got_and_same8': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low8_def x86_and_def', 'got_and_same16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low16_def x86_and_def', 'got_and_same32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_and_def', 'got_and_same_zero8': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_and_def x86_zero8_def', 'got_and_same_zero16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_and_def x86_zero16_def', 'got_and_same_zero32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_and_def', 'got_or_same': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_or_def', 'got_or_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_or_def', 'got_or_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_or_def', 'got_low_low': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def', 'got_low_add': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_low64_def', 'got_low_sub': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_sub64_def', 'got_low_mul': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_mul64_def', 'got_mul_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_mul64_def', 'got_mul_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_mul64_def', 'got_add_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_low64_def', 'got_add_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_low64_def', 'got_sub_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_sub64_def', 'got_sub_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_sub64_def', 'got_low8_low64': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low8_def x86_low64_def', 'got_low64_low8': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low8_def x86_low64_def', 'got_low64_zero8': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_zero8_def', 'got_zero8_low64': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_zero8_def', 'got_low8_low8': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low8_def', 'got_low8_zero8': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low8_def x86_zero8_def', 'got_zero8_low8': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low8_def x86_zero8_def', 'got_zero8_zero8': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero8_def', 'got_low8_low16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low8_def x86_low16_def', 'got_low8_zero16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low8_def x86_zero16_def', 'got_zero8_low16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low16_def x86_zero8_def', 'got_zero8_zero16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero16_def x86_zero8_def', 'got_low8_low32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_low8_def', 'got_low8_zero32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_low8_def', 'got_zero8_low32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero8_def', 'got_zero8_zero32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_zero8_def', 'got_low16_low64': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low16_def x86_low64_def', 'got_low64_low16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low16_def x86_low64_def', 'got_low64_zero16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_zero16_def', 'got_zero16_low64': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low64_def x86_zero16_def', 'got_low16_low8': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low8_def x86_low16_def', 'got_low16_zero8': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low16_def x86_zero8_def', 'got_low16_low16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low16_def', 'got_low16_zero16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low16_def x86_zero16_def', 'got_zero16_low16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low16_def x86_zero16_def', 'got_zero16_zero16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero16_def', 'got_low16_low32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_low16_def', 'got_low16_zero32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_low16_def', 'got_zero16_low32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero16_def', 'got_zero16_zero32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_zero16_def', 'got_low32_low64': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_low64_def', 'got_low64_low32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_low64_def', 'got_low64_zero32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_low64_def', 'got_zero32_low64': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_low64_def', 'got_low32_low8': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_low8_def', 'got_low32_zero8': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero8_def', 'got_low32_low16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_low16_def', 'got_low32_zero16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero16_def', 'got_low32_low32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def', 'got_low32_zero32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def', 'got_zero32_low32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def', 'got_zero32_zero32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def', 'got_low32_add32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_add32_def', 'got_low32_sub32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_sub32_def', 'got_low32_mul32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_mul32_def', 'got_add32_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_add32_def', 'got_add32_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_add32_def', 'got_add32_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_add32_def', 'got_add32_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_add32_def', 'got_sub32_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_sub32_def', 'got_sub32_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_sub32_def', 'got_sub32_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_sub32_def', 'got_sub32_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_sub32_def', 'got_mul32_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_mul32_def', 'got_mul32_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_mul32_def', 'got_mul32_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_mul32_def', 'got_mul32_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_mul32_def', 'got_put8_low': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low8_def x86_put8_def', 'got_put8_zero': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_put8_def x86_zero8_def', 'got_low8_put8': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low8_def x86_put8_def', 'got_zero8_put8': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_put8_def x86_zero8_def', 'got_put16_low': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low16_def x86_put16_def', 'got_put16_zero': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_put16_def x86_zero16_def', 'got_low8_put16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low8_def x86_put16_def', 'got_zero8_put16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_put16_def x86_zero8_def', 'got_low16_put16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low16_def x86_put16_def', 'got_zero16_put16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_put16_def x86_zero16_def', 'got_low_add64_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_low32_def', 'got_zero_add64_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_low32_def x86_zero32_def', 'got_low_add64_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_low32_def x86_zero32_def', 'got_zero_add64_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_zero32_def', 'got_low_add64_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_low32_def', 'got_zero_add64_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_low32_def x86_zero32_def', 'got_low_add64_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_low32_def x86_zero32_def', 'got_zero_add64_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_add64_def x86_zero32_def', 'got_low_sub64_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_sub64_def', 'got_zero_sub64_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_sub64_def', 'got_low_sub64_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_sub64_def', 'got_zero_sub64_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_sub64_def', 'got_low_sub64_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_sub64_def', 'got_zero_sub64_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_sub64_def', 'got_low_sub64_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_sub64_def', 'got_zero_sub64_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_sub64_def', 'got_low_mul64_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_mul64_def', 'got_zero_mul64_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_mul64_def', 'got_low_mul64_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_mul64_def', 'got_zero_mul64_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_mul64_def', 'got_low_mul64_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_mul64_def', 'got_zero_mul64_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_mul64_def', 'got_low_mul64_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_mul64_def', 'got_zero_mul64_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_mul64_def', 'got_pick_low8': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low8_def x86_movsbq_def', 'got_pick_low16': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low16_def x86_movswq_def', 'got_pick_low32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_movslq_def', 'got_pick_zero32': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_movl_def', 'got_mulu_low_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_mul64_def x86_mulu32_def', 'got_mulu_low_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_low32_def x86_zero32_def x86_mul64_def x86_mulu32_def', 'got_mulu_zero_l': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_mul64_def x86_mulu32_def', 'got_mulu_zero_r': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_mul64_def x86_mulu32_def', 'got_low_mulu': 'cut_add cut_sub cut_mul cut_and cut_or cut_xor cut_sub_r add_turn mul_turn and_turn or_turn xor_turn plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 add_none mul_one mul_none sub_none add_group add_sub sub_self sub_sub and_self or_self or_none xor_none x86_zero32_def x86_low64_def x86_mul64_def x86_mulu32_def'})
CASES['lenses/laws'] = dict(constant='nothing', about='''A lens L reads one part of a whole, get(L, S), and replaces it, put(L, A, S).

Three laws are enough for all that follows. Two things that a lens is often asked for are not among them, because they are false for the
memory of a computer, for the low bits of a register and for a place of an array. What is read back may be less than what was put: that is
cut(L, A, S). And putting back what is there may tidy up the whole: that is clean(L, S). Both are defined here, and nothing is assumed of them.''', axioms='''
        put_last    : put(L, B, put(L, A, S)) = put(L, B, S)
        put_is_clean : put(L, get(L, put(L, A, S)), put(L, A, S)) = put(L, A, S)
        clean_reads : get(L, put(L, get(L, S), S)) = get(L, S)''', defs='''
        clean       : clean(L, S) = put(L, get(L, S), S)
        cut         : cut(L, A, S) = get(L, put(L, A, S))''', goals='''
        put_cut     : put(L, cut(L, A, S), S) = put(L, A, S)
        cut_cut     : cut(L, cut(L, A, S), S) = cut(L, A, S)
        cut_get     : cut(L, get(L, S), S) = get(L, S)
        cut_put     : cut(L, A, put(L, B, S)) = cut(L, A, S)
        clean_put   : clean(L, put(L, A, S)) = put(L, A, S)
        get_clean   : get(L, clean(L, S)) = get(L, S)
        clean_clean : clean(L, clean(L, S)) = clean(L, S)
        put_clean   : put(L, A, clean(L, S)) = put(L, A, S)
        rest_put    : put(L, nothing, put(L, A, S)) = put(L, nothing, S)
        put_rest    : put(L, A, put(L, nothing, S)) = put(L, A, S)
        part_and_rest : put(L, get(L, S), put(L, nothing, S)) = clean(L, S)''')
CASES['lenses/fitted'] = dict(constant='nothing', on=['lenses/laws'], about='''Lenses where what is read back depends only on what was put, and not on the whole: fit(L, A).

A place of an array is no such lens, because it may be outside of the array. change(L, F, S) runs the program F on the part.''', axioms='''
        get_put     : get(L, put(L, A, S)) = fit(L, A)
        do_after    : do(after(F, G), A) = do(G, do(F, A))
        do_fitted   : do(fitted(L), A) = fit(L, A)
        do_stay     : do(stay, A) = A''', defs='''
        change      : change(L, F, S) = put(L, do(F, get(L, S)), S)''', goals='''
        fit_fit     : fit(L, fit(L, A)) = fit(L, A)
        fit_get     : fit(L, get(L, S)) = get(L, S)
        put_fit     : put(L, fit(L, A), S) = put(L, A, S)
        change_stay : change(L, stay, S) = clean(L, S)
        get_change  : get(L, change(L, F, S)) = fit(L, do(F, get(L, S)))
        change_twice : change(L, G, change(L, F, S)) = change(L, after(after(F, fitted(L)), G), S)''')
CASES['lenses/inside'] = dict(constant='nothing', on=['lenses/fitted'], about='''A lens inside a lens is a lens.

P is a pair of lenses, outer(P) and inner(P), where the part that outer(P) reads is the whole of inner(P). within_get and within_put are
the two together. One thing is asked of the pair: what the inner lens puts into a part that fits, still fits.''', axioms='''
        fits_inside : fit(outer(P), put(inner(P), A, S)) = put(inner(P), A, fit(outer(P), S))''', defs='''
        within_get  : within_get(P, S) = get(inner(P), get(outer(P), S))
        within_put  : within_put(P, A, S) = put(outer(P), put(inner(P), A, get(outer(P), S)), S)''', goals='''
        within_last : within_put(P, B, within_put(P, A, S)) = within_put(P, B, S)
        within_get_put : within_get(P, within_put(P, A, S)) = fit(inner(P), A)
        within_clean_put : within_put(P, within_get(P, within_put(P, A, S)), within_put(P, A, S)) = within_put(P, A, S)
        within_get_clean : within_get(P, within_put(P, within_get(P, S), S)) = within_get(P, S)''')
CASES['lenses/apart'] = dict(constant='nothing', on=['lenses/fitted'], about='''Two lenses that are apart: it makes no difference which part is put first.

P is such a pair, one(P) and other(P), and both tidy up the whole in the same way. That a put does not change what the other lens reads
is a theorem, not an assumption, and so is that the two together are one lens, both_get and both_put.''', axioms='''
        put_turn    : put(one(P), A, put(other(P), B, S)) = put(other(P), B, put(one(P), A, S))
        clean_turn  : put(one(P), get(one(P), S), S) = put(other(P), get(other(P), S), S)
        left_pair   : left(pair(A, B)) = A
        right_pair  : right(pair(A, B)) = B''', defs='''
        both_get    : both_get(P, S) = pair(get(one(P), S), get(other(P), S))
        both_put    : both_put(P, C, S) = put(one(P), left(C), put(other(P), right(C), S))''', goals='''
        get_past    : get(one(P), put(other(P), B, S)) = get(one(P), S)
        get_past_one : get(other(P), put(one(P), A, S)) = get(other(P), S)
        change_turn : change(one(P), F, change(other(P), G, S)) = change(other(P), G, change(one(P), F, S))
        both_last   : both_put(P, D, both_put(P, C, S)) = both_put(P, D, S)
        both_get_put : both_get(P, both_put(P, C, S)) = pair(fit(one(P), left(C)), fit(other(P), right(C)))
        both_clean  : both_put(P, both_get(P, S), S) = clean(one(P), S)
        both_clean_put : both_put(P, both_get(P, both_put(P, C, S)), both_put(P, C, S)) = both_put(P, C, S)
        both_get_clean : both_get(P, both_put(P, both_get(P, S), S)) = both_get(P, S)''')
CASES['lenses/pairs'] = dict(constant='nothing', about='''The two halves of a pair are lenses, and they are apart: the laws of lenses/laws and lenses/apart hold.

Nothing is assumed of a value that is no pair. first and second give something for it, and tidy makes a pair of that.''', axioms='''
        first_pair  : first(pair(A, B)) = A
        second_pair : second(pair(A, B)) = B''', defs='''
        set_first   : set_first(A, S) = pair(A, second(S))
        set_second  : set_second(B, S) = pair(first(S), B)
        tidy        : tidy(S) = pair(first(S), second(S))''', goals='''
        first_last  : set_first(B, set_first(A, S)) = set_first(B, S)
        first_get_put : first(set_first(A, S)) = A
        first_clean : set_first(first(S), S) = tidy(S)
        first_tidy  : first(tidy(S)) = first(S)
        first_is_tidy : tidy(set_first(A, S)) = set_first(A, S)
        second_last : set_second(B, set_second(A, S)) = set_second(B, S)
        second_get_put : second(set_second(A, S)) = A
        second_clean : set_second(second(S), S) = tidy(S)
        second_tidy : second(tidy(S)) = second(S)
        second_is_tidy : tidy(set_second(A, S)) = set_second(A, S)
        halves_turn : set_first(A, set_second(B, S)) = set_second(B, set_first(A, S))''')
CASES['lenses/processor'] = dict(constant='n_1', on=['lenses/laws', 'numbers/cuts'], about='''Memory, registers and arrays, as byssus has them for x86-64, are lenses.

place(A, N) is the lens of N bytes at address A, low_8 and low_16 are the low bits of a register, and entry(I) is a place of an array.
What is said here of these lenses is not proved: the test in tests/test_lenses.py compares both sides on random values. The rules below, which byssus
takes on trust one by one, follow.''', axioms='''
        peek_is     : peek(cons(A, N), M) = get(place(A, N), M)
        poke_is     : poke(cons(cons(A, N), V), M) = put(place(A, N), V, M)
        read_1      : get(place(A, n_1), put(place(A, n_1), V, M)) = wrap(n_8, V)
        read_2      : get(place(A, n_2), put(place(A, n_2), V, M)) = wrap(n_16, V)
        read_4      : get(place(A, n_4), put(place(A, n_4), V, M)) = wrap(n_32, V)
        read_8      : get(place(A, n_8), put(place(A, n_8), V, M)) = wrap(n_64, V)
        tidy_1      : put(place(A, n_1), get(place(A, n_1), M), M) = tidied(M)
        tidy_2      : put(place(A, n_2), get(place(A, n_2), M), M) = tidied(M)
        tidy_4      : put(place(A, n_4), get(place(A, n_4), M), M) = tidied(M)
        tidy_8      : put(place(A, n_8), get(place(A, n_8), M), M) = tidied(M)
        low_8_is    : mod(R, n_256) = get(low_8, R)
        low_16_is   : mod(R, n_65536) = get(low_16, R)
        put_8_is    : x86_put8(R, A) = put(low_8, A, R)
        put_16_is   : x86_put16(R, A) = put(low_16, A, R)
        read_low_8  : get(low_8, put(low_8, A, R)) = mod(A, n_256)
        read_low_16 : get(low_16, put(low_16, A, R)) = mod(A, n_65536)
        empty_8     : put(low_8, A, n_0) = mod(A, n_256)
        empty_16    : put(low_16, A, n_0) = mod(A, n_65536)
        at_is       : array_at(X, I) = get(entry(I), X)
        array_put_is : array_put(X, I, V) = put(entry(I), V, X)''', defs='''x86_load64 : x86_load64(X, Y) = peek(cons(X, n_8), Y)
x86_store64 : x86_store64(X, Y, Z) = poke(cons(cons(Y, n_8), X), Z)
x86_load8 : x86_load8(X, Y) = peek(cons(X, n_1), Y)
x86_load16 : x86_load16(X, Y) = peek(cons(X, n_2), Y)
x86_load32 : x86_load32(X, Y) = peek(cons(X, n_4), Y)
x86_store8 : x86_store8(X, Y, Z) = poke(cons(cons(Y, n_1), X), Z)
x86_store16 : x86_store16(X, Y, Z) = poke(cons(cons(Y, n_2), X), Z)
x86_store32 : x86_store32(X, Y, Z) = poke(cons(cons(Y, n_4), X), Z)
x86_memory : x86_memory(X) = x86_store64(x86_load64(n_0, X), n_0, X)''', goals='''word_put_get : peek(cons(X, n_8), poke(cons(cons(X, n_8), Y), Z)) = wrap(n_64, Y)
word_put_put : poke(cons(cons(X, n_8), Y), poke(cons(cons(X, n_8), Z), W)) = poke(cons(cons(X, n_8), Y), W)
word_get_put : poke(cons(cons(X, n_8), peek(cons(X, n_8), poke(cons(cons(Y, n_8), Z), W))), poke(cons(cons(Y, n_8), Z), W)) = poke(cons(cons(Y, n_8), Z), W)
store_back : x86_store64(x86_load64(X, Y), X, Y) = x86_memory(Y)
memory_read8 : x86_load8(X, x86_memory(Y)) = x86_load8(X, Y)
memory_read16 : x86_load16(X, x86_memory(Y)) = x86_load16(X, Y)
memory_read32 : x86_load32(X, x86_memory(Y)) = x86_load32(X, Y)
memory_read : x86_load64(X, x86_memory(Y)) = x86_load64(X, Y)
memory_twice : x86_memory(x86_memory(X)) = x86_memory(X)
memory_stored8 : x86_memory(x86_store8(X, Y, Z)) = x86_store8(X, Y, Z)
memory_stored16 : x86_memory(x86_store16(X, Y, Z)) = x86_store16(X, Y, Z)
memory_stored32 : x86_memory(x86_store32(X, Y, Z)) = x86_store32(X, Y, Z)
memory_stored : x86_memory(x86_store64(X, Y, Z)) = x86_store64(X, Y, Z)
stored_cut8_low8 : x86_store8(x86_low8(X), Y, Z) = x86_store8(X, Y, Z)
stored_cut8_zero8 : x86_store8(x86_zero8(X), Y, Z) = x86_store8(X, Y, Z)
stored_cut8_low16 : x86_store8(x86_low16(X), Y, Z) = x86_store8(X, Y, Z)
stored_cut8_zero16 : x86_store8(x86_zero16(X), Y, Z) = x86_store8(X, Y, Z)
stored_cut8_low32 : x86_store8(x86_low32(X), Y, Z) = x86_store8(X, Y, Z)
stored_cut8_zero32 : x86_store8(x86_zero32(X), Y, Z) = x86_store8(X, Y, Z)
stored_cut8_low64 : x86_store8(x86_low64(X), Y, Z) = x86_store8(X, Y, Z)
stored_cut16_low16 : x86_store16(x86_low16(X), Y, Z) = x86_store16(X, Y, Z)
stored_cut16_zero16 : x86_store16(x86_zero16(X), Y, Z) = x86_store16(X, Y, Z)
stored_cut16_low32 : x86_store16(x86_low32(X), Y, Z) = x86_store16(X, Y, Z)
stored_cut16_zero32 : x86_store16(x86_zero32(X), Y, Z) = x86_store16(X, Y, Z)
stored_cut16_low64 : x86_store16(x86_low64(X), Y, Z) = x86_store16(X, Y, Z)
stored_cut32_low32 : x86_store32(x86_low32(X), Y, Z) = x86_store32(X, Y, Z)
stored_cut32_zero32 : x86_store32(x86_zero32(X), Y, Z) = x86_store32(X, Y, Z)
stored_cut32_low64 : x86_store32(x86_low64(X), Y, Z) = x86_store32(X, Y, Z)
low_load : x86_low64(x86_load64(X, Y)) = x86_load64(X, Y)
low32_load32 : x86_low32(x86_load32(X, Y)) = x86_load32(X, Y)
store8_low : x86_store8(x86_low8(X), Y, Z) = x86_store8(X, Y, Z)
store8_zero : x86_store8(x86_zero8(X), Y, Z) = x86_store8(X, Y, Z)
store16_low : x86_store16(x86_low16(X), Y, Z) = x86_store16(X, Y, Z)
store16_zero : x86_store16(x86_zero16(X), Y, Z) = x86_store16(X, Y, Z)
store32_low : x86_store32(x86_low32(X), Y, Z) = x86_store32(X, Y, Z)
store32_zero : x86_store32(x86_zero32(X), Y, Z) = x86_store32(X, Y, Z)
store8_put : x86_store8(x86_put8(X, Y), Z, W) = x86_store8(Y, Z, W)
store16_put : x86_store16(x86_put16(X, Y), Z, W) = x86_store16(Y, Z, W)
put8_low : x86_put8(X, x86_low8(Y)) = x86_put8(X, Y)
put8_zero : x86_put8(X, x86_zero8(Y)) = x86_put8(X, Y)
low8_put8 : x86_low8(x86_put8(X, Y)) = x86_low8(Y)
zero_put8 : x86_put8(n_0, X) = x86_zero8(X)
zero_put16 : x86_put16(n_0, X) = x86_zero16(X)
zero8_put8 : x86_zero8(x86_put8(X, Y)) = x86_zero8(Y)
put16_low : x86_put16(X, x86_low16(Y)) = x86_put16(X, Y)
put16_zero : x86_put16(X, x86_zero16(Y)) = x86_put16(X, Y)
low8_put16 : x86_low8(x86_put16(X, Y)) = x86_low8(Y)
zero8_put16 : x86_zero8(x86_put16(X, Y)) = x86_zero8(Y)
low16_put16 : x86_low16(x86_put16(X, Y)) = x86_low16(Y)
zero16_put16 : x86_zero16(x86_put16(X, Y)) = x86_zero16(Y)
array_put_last : array_put(array_put(X, I, V), I, W) = array_put(X, I, W)
array_put_read : array_put(X, I, array_at(array_put(X, I, V), I)) = array_put(X, I, V)
array_read_clean : array_at(array_put(X, I, array_at(X, I)), I) = array_at(X, I)''', use_for={'word_put_get': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'word_put_put': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'word_get_put': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'store_back': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_memory_def x86_store64_def x86_load64_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'memory_read8': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_load8_def x86_memory_def x86_store64_def x86_load64_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'memory_read16': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_load16_def x86_memory_def x86_store64_def x86_load64_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'memory_read32': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_load32_def x86_memory_def x86_store64_def x86_load64_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'memory_read': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_load64_def x86_memory_def x86_store64_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'memory_twice': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_memory_def x86_store64_def x86_load64_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'memory_stored8': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store8_def x86_memory_def x86_store64_def x86_load64_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'memory_stored16': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store16_def x86_memory_def x86_store64_def x86_load64_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'memory_stored32': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store32_def x86_memory_def x86_store64_def x86_load64_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'memory_stored': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store64_def x86_memory_def x86_load64_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'stored_cut8_low8': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store8_def x86_low8_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'stored_cut8_zero8': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store8_def x86_zero8_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'stored_cut8_low16': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store8_def x86_low16_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'stored_cut8_zero16': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store8_def x86_zero16_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'stored_cut8_low32': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store8_def x86_low32_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'stored_cut8_zero32': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store8_def x86_zero32_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'stored_cut8_low64': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store8_def x86_low64_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'stored_cut16_low16': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store16_def x86_low16_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'stored_cut16_zero16': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store16_def x86_zero16_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'stored_cut16_low32': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store16_def x86_low32_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'stored_cut16_zero32': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store16_def x86_zero32_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'stored_cut16_low64': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store16_def x86_low64_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'stored_cut32_low32': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store32_def x86_low32_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'stored_cut32_zero32': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store32_def x86_zero32_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'stored_cut32_low64': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store32_def x86_low64_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'low_load': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_load64_def x86_low64_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'low32_load32': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_load32_def x86_low32_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'store8_low': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store8_def x86_low8_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'store8_zero': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store8_def x86_zero8_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'store16_low': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store16_def x86_low16_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'store16_zero': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store16_def x86_zero16_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'store32_low': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store32_def x86_low32_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'store32_zero': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store32_def x86_zero32_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'store8_put': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store8_def x86_put8_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'store16_put': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_store16_def x86_put16_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'put8_low': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_put8_def x86_low8_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'put8_zero': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_put8_def x86_zero8_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'low8_put8': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_low8_def x86_put8_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'zero_put8': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_zero8_def x86_put8_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'zero_put16': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_zero16_def x86_put16_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'zero8_put8': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_zero8_def x86_put8_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'put16_low': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_put16_def x86_low16_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'put16_zero': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_put16_def x86_zero16_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'low8_put16': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_low8_def x86_put16_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'zero8_put16': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_zero8_def x86_put16_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'low16_put16': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_low16_def x86_put16_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'zero16_put16': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_zero16_def x86_put16_def x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'array_put_last': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'array_put_read': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_low8_def x86_low16_def x86_low32_def x86_low64_def', 'array_read_clean': 'put_last put_cut cut_def cut_get clean_put get_clean clean_clean clean_def peek_is poke_is read_1 read_2 read_4 read_8 tidy_1 tidy_2 tidy_4 tidy_8 low_8_is low_16_is put_8_is put_16_is read_low_8 read_low_16 empty_8 empty_16 at_is array_put_is plain_of_cut_8 cut_of_plain_8 plain_of_cut_16 cut_of_plain_16 plain_of_cut_32 cut_of_plain_32 plain_of_cut_64 cut_of_plain_64 plain_8_16 fits_8_16 plain_fits_8_16 plain_16_32 fits_16_32 plain_fits_16_32 plain_32_64 fits_32_64 plain_fits_32_64 x86_low8_def x86_low16_def x86_low32_def x86_low64_def'})

# ------------------------------------------------------------ worlds: a wire that carries a state
CASES['worlds/steps'] = dict(constant='nothing', on=['lenses/fitted', 'lenses/pairs'], about='''A wire that carries a state through a program: memory, what was printed, the files of a computer, or all of it.

A step P is a program from a pair (state, input) to a pair (next state, output). after(P, Q) from lenses/fitted is one step after the other.

pure(F)     the program F as a step: it doesn't look at the state and doesn't change it
beside(P)   P with something else beside its input, on the right, that is passed on. aside(P) has it on the left
neat(P)     P, where what it gives is made a pair. A step already gives a pair, so this is P

Nothing else is assumed: these are the programs themselves.''', axioms='''
        do_pure     : do(pure(F), pair(S, A)) = pair(S, do(F, A))
        do_beside   : do(beside(P), pair(S, pair(A, B))) = pair(first(do(P, pair(S, A))), pair(second(do(P, pair(S, A))), B))
        do_aside    : do(aside(P), pair(S, pair(B, A))) = pair(first(do(P, pair(S, A))), pair(B, second(do(P, pair(S, A)))))
        do_neat     : do(neat(P), A) = pair(first(do(P, A)), second(do(P, A)))''', defs='''
        state_after : state_after(P, S, A) = first(do(P, pair(S, A)))
        answer      : answer(P, S, A) = second(do(P, pair(S, A)))''', goals='''
        pure_stay   : do(pure(stay), pair(S, A)) = pair(S, A)
        pure_after  : do(pure(after(F, G)), pair(S, A)) = do(after(pure(F), pure(G)), pair(S, A))
        pure_first  : do(after(pure(F), P), pair(S, A)) = do(P, pair(S, do(F, A)))
        after_group : do(after(after(P, Q), R), A) = do(after(P, after(Q, R)), A)
        after_state : state_after(after(neat(P), Q), S, A) = state_after(Q, state_after(P, S, A), answer(P, S, A))
        after_answer : answer(after(neat(P), Q), S, A) = answer(Q, state_after(P, S, A), answer(P, S, A))
        beside_after : do(beside(after(neat(P), Q)), pair(S, pair(A, B))) = do(after(beside(P), beside(Q)), pair(S, pair(A, B)))
        aside_after : do(aside(after(neat(P), Q)), pair(S, pair(B, A))) = do(after(aside(P), aside(Q)), pair(S, pair(B, A)))
        beside_pure : do(beside(pure(F)), pair(S, pair(A, B))) = pair(S, pair(do(F, A), B))
        pure_turn   : do(after(beside(P), aside(pure(F))), pair(S, pair(A, B))) = do(after(aside(pure(F)), beside(P)), pair(S, pair(A, B)))''', use_for={'pure_stay': 'answer_def do_after do_aside do_beside do_neat do_pure do_stay first_pair second_pair state_after_def', 'pure_after': 'answer_def do_after do_aside do_beside do_neat do_pure do_stay first_pair second_pair state_after_def', 'pure_first': 'answer_def do_after do_aside do_beside do_neat do_pure do_stay first_pair second_pair state_after_def', 'after_group': 'answer_def do_after do_aside do_beside do_neat do_pure do_stay first_pair second_pair state_after_def', 'after_state': 'answer_def do_after do_aside do_beside do_neat do_pure do_stay first_pair second_pair state_after_def', 'after_answer': 'answer_def do_after do_aside do_beside do_neat do_pure do_stay first_pair second_pair state_after_def', 'beside_after': 'answer_def do_after do_aside do_beside do_neat do_pure do_stay first_pair second_pair state_after_def', 'aside_after': 'answer_def do_after do_aside do_beside do_neat do_pure do_stay first_pair second_pair state_after_def', 'beside_pure': 'answer_def do_after do_aside do_beside do_neat do_pure do_stay first_pair second_pair state_after_def', 'pure_turn': 'answer_def do_after do_aside do_beside do_neat do_pure do_stay first_pair second_pair state_after_def'})
CASES['worlds/looks'] = dict(constant='nothing', on=['worlds/steps'], about='''Steps that only look: what they answer may depend on the state, but the state stays as it is.

look(F) gives what F gives for the state and the input. Two looks can change order, looking twice is looking once, and a look whose
answer nobody uses can go. None of the three holds for all steps: reading the next line of a file is a step, and no look.''', axioms='''
        do_look     : do(look(F), pair(S, A)) = pair(S, do(F, pair(S, A)))
        do_forget   : do(forget, A) = nothing
        do_twice    : do(twice, A) = pair(A, A)''', defs='''''', goals='''
        look_keeps  : state_after(look(F), S, A) = S
        look_answer : answer(look(F), S, A) = do(F, pair(S, A))
        beside_look : do(beside(look(F)), pair(S, pair(A, B))) = pair(S, pair(do(F, pair(S, A)), B))
        aside_look  : do(aside(look(F)), pair(S, pair(B, A))) = pair(S, pair(B, do(F, pair(S, A))))
        look_turn   : do(after(beside(look(F)), aside(look(G))), pair(S, pair(A, B))) = do(after(aside(look(G)), beside(look(F))), pair(S, pair(A, B)))
        look_gone   : do(after(look(F), pure(forget)), pair(S, A)) = do(pure(forget), pair(S, A))
        look_once   : do(after(pure(twice), after(beside(look(F)), aside(look(F)))), pair(S, A)) = do(after(look(F), pure(twice)), pair(S, A))
        look_after  : do(after(look(F), look(G)), pair(S, A)) = do(look(after(look(F), G)), pair(S, A))''', use_for={'look_keeps': 'answer_def do_after do_aside do_beside do_forget do_look do_neat do_pure do_stay do_twice first_pair second_pair state_after_def', 'look_answer': 'answer_def do_after do_aside do_beside do_forget do_look do_neat do_pure do_stay do_twice first_pair second_pair state_after_def', 'beside_look': 'answer_def do_after do_aside do_beside do_forget do_look do_neat do_pure do_stay do_twice first_pair second_pair state_after_def', 'aside_look': 'answer_def do_after do_aside do_beside do_forget do_look do_neat do_pure do_stay do_twice first_pair second_pair state_after_def', 'look_turn': 'aside_look beside_look do_after look_answer look_keeps', 'look_gone': 'answer_def do_after do_aside do_beside do_forget do_look do_neat do_pure do_stay do_twice first_pair second_pair state_after_def', 'look_once': 'do_after do_stay do_pure do_beside do_aside do_neat first_pair second_pair do_look do_twice', 'look_after': 'answer_def do_after do_aside do_beside do_forget do_look do_neat do_pure do_stay do_twice first_pair second_pair state_after_def'})
CASES['worlds/through'] = dict(constant='nothing', on=['worlds/steps'], about='''A step on a part of the state is a step on the whole: get the part, do the step, put the next state back.

L is any lens. So a program that uses one word of memory, one file or what was printed is written for that part alone. Doing two steps through
a lens is doing both on the part, when the lens gives back what was put. Else it cuts what is between them, and kept(L) says how.''', axioms='''
        do_through  : do(through(L, P), pair(S, A)) = pair(put(L, first(do(P, pair(get(L, S), A))), S), second(do(P, pair(get(L, S), A))))
        do_kept     : do(kept(L), pair(S, A)) = pair(fit(L, S), A)''', defs='''''', goals='''
        through_stay : do(through(L, stay), pair(S, A)) = pair(clean(L, S), A)
        through_pure : do(through(L, pure(F)), pair(S, A)) = pair(clean(L, S), do(F, A))
        through_part : get(L, state_after(through(L, P), S, A)) = fit(L, state_after(P, get(L, S), A))
        through_answer : answer(through(L, P), S, A) = answer(P, get(L, S), A)
        through_neat : do(through(L, neat(P)), pair(S, A)) = do(through(L, P), pair(S, A))
        through_two : do(through(L, Q), do(through(L, P), pair(S, A))) = pair(put(L, first(do(Q, do(kept(L), do(neat(P), pair(get(L, S), A))))), S), second(do(Q, do(kept(L), do(neat(P), pair(get(L, S), A))))))
        through_after : do(after(through(L, P), through(L, Q)), pair(S, A)) = do(through(L, after(after(neat(P), kept(L)), Q)), pair(S, A))
        beside_through : do(beside(through(L, P)), pair(S, pair(A, B))) = pair(put(L, first(do(P, pair(get(L, S), A))), S), pair(second(do(P, pair(get(L, S), A))), B))
        aside_through : do(aside(through(L, P)), pair(S, pair(B, A))) = pair(put(L, first(do(P, pair(get(L, S), A))), S), pair(B, second(do(P, pair(get(L, S), A)))))
        through_beside : do(through(L, beside(P)), pair(S, pair(A, B))) = do(beside(through(L, P)), pair(S, pair(A, B)))
        through_aside : do(through(L, aside(P)), pair(S, pair(B, A))) = do(aside(through(L, P)), pair(S, pair(B, A)))''', use_for={'through_stay': 'answer_def clean_def clean_put do_after do_aside do_beside do_kept do_neat do_pure do_stay do_through first_pair fit_fit fit_get get_clean get_put put_fit put_last second_pair state_after_def', 'through_pure': 'answer_def clean_def clean_put do_after do_aside do_beside do_kept do_neat do_pure do_stay do_through first_pair fit_fit fit_get get_clean get_put put_fit put_last second_pair state_after_def', 'through_part': 'answer_def clean_def clean_put do_after do_aside do_beside do_kept do_neat do_pure do_stay do_through first_pair fit_fit fit_get get_clean get_put put_fit put_last second_pair state_after_def', 'through_answer': 'answer_def do_after do_aside do_beside do_kept do_neat do_pure do_stay do_through first_pair second_pair state_after_def', 'through_neat': 'answer_def do_after do_aside do_beside do_kept do_neat do_pure do_stay do_through first_pair second_pair state_after_def', 'through_two': 'do_after do_stay do_pure do_beside do_aside do_neat first_pair second_pair do_through do_kept get_put put_last', 'through_after': 'answer_def clean_def clean_put do_after do_aside do_beside do_kept do_neat do_pure do_stay do_through first_pair fit_fit fit_get get_clean get_put put_fit put_last second_pair state_after_def through_answer through_neat through_part through_pure through_stay through_two', 'beside_through': 'answer_def clean_def clean_put do_after do_aside do_beside do_kept do_neat do_pure do_stay do_through first_pair fit_fit fit_get get_clean get_put put_fit put_last second_pair state_after_def through_after through_answer through_neat through_part through_pure through_stay through_two', 'aside_through': 'answer_def beside_through clean_def clean_put do_after do_aside do_beside do_kept do_neat do_pure do_stay do_through first_pair fit_fit fit_get get_clean get_put put_fit put_last second_pair state_after_def through_after through_answer through_neat through_part through_pure through_stay through_two', 'through_beside': 'answer_def aside_through beside_through clean_def clean_put do_after do_aside do_beside do_kept do_neat do_pure do_stay do_through first_pair fit_fit fit_get get_clean get_put put_fit put_last second_pair state_after_def through_after through_answer through_neat through_part through_pure through_stay through_two', 'through_aside': 'answer_def aside_through beside_through clean_def clean_put do_after do_aside do_beside do_kept do_neat do_pure do_stay do_through first_pair fit_fit fit_get get_clean get_put put_fit put_last second_pair state_after_def through_after through_answer through_beside through_neat through_part through_pure through_stay through_two'})
CASES['worlds/inside'] = dict(constant='nothing', on=['lenses/inside', 'worlds/through'], about='''A step through a lens inside a lens: going in twice is going in once, through both. One file of one folder of one disk.''', axioms='''
        get_within  : get(within(P), S) = within_get(P, S)
        put_within  : put(within(P), A, S) = within_put(P, A, S)''', defs='''''', goals='''
        through_within : do(through(outer(X), through(inner(X), P)), pair(S, A)) = do(through(within(X), P), pair(S, A))''', use_for={'through_within': 'answer_def clean_def clean_put do_after do_aside do_beside do_kept do_neat do_pure do_stay do_through first_pair fit_fit fit_get fits_inside get_clean get_put get_within put_fit put_last put_within second_pair state_after_def within_get_def within_put_def'})
CASES['worlds/apart'] = dict(constant='nothing', on=['lenses/apart', 'worlds/through'], about='''Steps on two parts that are apart: they can change order, and neither sees what the other does.

P and Q are any programs at all, so this also holds for a program that nobody can look inside, like a function of a C library, as soon as one
thing is known of it: that it is a step through one(X), so it reads and changes that part and nothing else.''', axioms='''''', defs='''''', goals='''
        others_stay : get(other(X), state_after(through(one(X), P), S, A)) = get(other(X), S)
        others_unseen : answer(through(one(X), P), put(other(X), B, S), A) = answer(through(one(X), P), S, A)
        one_then_other : do(aside(through(other(X), Q)), do(beside(through(one(X), P)), pair(S, pair(A, B)))) = pair(put(other(X), first(do(Q, pair(get(other(X), S), B))), put(one(X), first(do(P, pair(get(one(X), S), A))), S)), pair(second(do(P, pair(get(one(X), S), A))), second(do(Q, pair(get(other(X), S), B)))))
        other_then_one : do(beside(through(one(X), P)), do(aside(through(other(X), Q)), pair(S, pair(A, B)))) = pair(put(one(X), first(do(P, pair(get(one(X), S), A))), put(other(X), first(do(Q, pair(get(other(X), S), B))), S)), pair(second(do(P, pair(get(one(X), S), A))), second(do(Q, pair(get(other(X), S), B)))))
        steps_turn  : do(after(beside(through(one(X), P)), aside(through(other(X), Q))), pair(S, pair(A, B))) = do(after(aside(through(other(X), Q)), beside(through(one(X), P))), pair(S, pair(A, B)))''', use_for={'others_stay': 'answer_def both_get_def both_put_def clean_def clean_put clean_turn do_after do_aside do_beside do_kept do_neat do_pure do_stay do_through first_pair fit_fit fit_get get_clean get_past get_past_one get_put left_pair put_fit put_last put_turn right_pair second_pair state_after_def', 'others_unseen': 'answer_def both_get_def both_put_def clean_def clean_put clean_turn do_after do_aside do_beside do_kept do_neat do_pure do_stay do_through first_pair fit_fit fit_get get_clean get_past get_past_one get_put left_pair put_fit put_last put_turn right_pair second_pair state_after_def', 'one_then_other': 'after_answer after_group after_state aside_after aside_through beside_after beside_pure beside_through clean_def clean_put do_after fit_fit fit_get get_clean get_past get_past_one get_put others_stay others_unseen pure_after pure_first pure_stay pure_turn put_fit put_last put_turn through_after through_answer through_aside through_beside through_neat through_part through_pure through_stay through_two', 'other_then_one': 'after_answer after_group after_state aside_after aside_through beside_after beside_pure beside_through clean_def clean_put do_after fit_fit fit_get get_clean get_past get_past_one get_put one_then_other others_stay others_unseen pure_after pure_first pure_stay pure_turn put_fit put_last put_turn through_after through_answer through_aside through_beside through_neat through_part through_pure through_stay through_two', 'steps_turn': 'answer_def both_get_def both_put_def clean_def clean_put clean_turn do_after do_aside do_beside do_kept do_neat do_pure do_stay do_through first_pair fit_fit fit_get get_clean get_past get_past_one get_put left_pair one_then_other other_then_one others_stay others_unseen put_fit put_last put_turn right_pair second_pair state_after_def'})
CASES['worlds/imitates'] = dict(constant='nothing', on=['worlds/through'], about='''One world imitates another: it gives the same answers, and its state can be read as a state of the other.

X is two steps, large(X) and small(X), with a program seen(X) that reads the small state in the large one. The one axiom says that a step of
large(X) looks like a step of small(X). Then so do two steps, one step after a pure one, and a step with something beside it, so nobody who
only gets the answers can tell which world it is. Every step through a lens is such an X.''', axioms='''
        imitates    : do(small(X), pair(do(seen(X), S), A)) = pair(do(seen(X), first(do(large(X), pair(S, A)))), second(do(large(X), pair(S, A))))
        do_on_state : do(on_state(F), A) = pair(do(F, first(A)), second(A))
        do_reads    : do(reads(L), S) = get(L, S)''', defs='''''', goals='''
        same_step   : do(after(neat(large(X)), on_state(seen(X))), pair(S, A)) = do(after(on_state(seen(X)), small(X)), pair(S, A))
        same_answer : answer(small(X), do(seen(X), S), A) = answer(large(X), S, A)
        same_pure   : do(after(pure(F), small(X)), do(on_state(seen(X)), pair(S, A))) = do(on_state(seen(X)), do(after(pure(F), neat(large(X))), pair(S, A)))
        same_two    : do(after(on_state(seen(X)), after(small(X), after(pure(F), small(X)))), pair(S, A)) = do(after(after(neat(large(X)), after(pure(F), neat(large(X)))), on_state(seen(X))), pair(S, A))
        same_beside : do(after(beside(large(X)), on_state(seen(X))), pair(S, pair(A, B))) = do(after(on_state(seen(X)), beside(small(X))), pair(S, pair(A, B)))
        read_through : do(on_state(reads(L)), do(through(L, P), pair(S, A))) = pair(fit(L, first(do(P, pair(get(L, S), A)))), second(do(P, pair(get(L, S), A))))
        read_before : do(kept(L), do(neat(P), do(on_state(reads(L)), pair(S, A)))) = pair(fit(L, first(do(P, pair(get(L, S), A)))), second(do(P, pair(get(L, S), A))))
        lens_step   : do(after(through(L, P), on_state(reads(L))), pair(S, A)) = do(after(on_state(reads(L)), after(neat(P), kept(L))), pair(S, A))''', use_for={'same_step': 'answer_def do_after do_aside do_beside do_neat do_on_state do_pure do_reads do_stay first_pair imitates second_pair state_after_def', 'same_answer': 'answer_def do_after do_aside do_beside do_neat do_on_state do_pure do_reads do_stay first_pair imitates second_pair state_after_def', 'same_pure': 'answer_def do_after do_aside do_beside do_neat do_on_state do_pure do_reads do_stay first_pair imitates second_pair state_after_def', 'same_two': 'do_after do_stay do_pure do_beside do_aside do_neat first_pair second_pair imitates do_on_state', 'same_beside': 'do_after do_stay do_pure do_beside do_aside do_neat first_pair second_pair imitates do_on_state', 'read_through': 'do_after do_stay do_pure do_beside do_aside do_neat first_pair second_pair do_through do_on_state do_reads get_put', 'read_before': 'answer_def clean_def clean_put do_after do_aside do_beside do_kept do_neat do_on_state do_pure do_reads do_stay do_through first_pair fit_fit fit_get get_clean get_put imitates put_fit put_last second_pair state_after_def', 'lens_step': 'answer_def clean_def clean_put do_after do_aside do_beside do_kept do_neat do_on_state do_pure do_reads do_stay do_through first_pair fit_fit fit_get get_clean get_put imitates put_fit put_last read_before read_through same_answer same_beside same_pure same_step same_two second_pair state_after_def'})
CASES['worlds/printing'] = dict(constant='nothing', on=['worlds/through'], about='''What was printed, as a state: it only grows at its end.

join puts one text after another. say prints its input, and gives nothing. What was there before stays and changes nothing: printing after
other text is printing alone, and then putting the other text in front.''', axioms='''
        join_group  : join(join(A, B), C) = join(A, join(B, C))
        join_empty  : join(A, empty) = A
        empty_join  : join(empty, A) = A
        do_say      : do(say, pair(S, A)) = pair(join(S, A), nothing)
        do_after_text : do(after_text(T), S) = join(T, S)
        do_print_both : do(join_both, pair(A, B)) = join(A, B)''', defs='''''', goals='''
        say_empty   : do(say, pair(S, empty)) = pair(S, nothing)
        say_twice   : state_after(say, state_after(say, S, A), B) = state_after(say, S, join(A, B))
        say_before  : state_after(say, join(T, S), A) = join(T, state_after(say, S, A))
        say_alone   : state_after(say, S, A) = join(S, state_after(say, empty, A))
        say_through : get(L, state_after(through(L, say), S, A)) = fit(L, join(get(L, S), A))''', use_for={'say_empty': 'answer_def do_after do_after_text do_aside do_beside do_neat do_print_both do_pure do_say do_stay empty_join first_pair join_empty join_group second_pair state_after_def', 'say_twice': 'answer_def do_after do_after_text do_aside do_beside do_neat do_print_both do_pure do_say do_stay empty_join first_pair join_empty join_group second_pair state_after_def', 'say_before': 'answer_def do_after do_after_text do_aside do_beside do_neat do_print_both do_pure do_say do_stay empty_join first_pair join_empty join_group second_pair state_after_def', 'say_alone': 'answer_def do_after do_after_text do_aside do_beside do_neat do_print_both do_pure do_say do_stay empty_join first_pair join_empty join_group second_pair state_after_def', 'say_through': 'answer_def clean_def clean_put do_after do_after_text do_aside do_beside do_kept do_neat do_print_both do_pure do_say do_stay do_through empty_join first_pair fit_fit fit_get get_clean get_put join_empty join_group put_fit put_last second_pair state_after_def'})
CASES['worlds/files'] = dict(constant='nothing', on=['worlds/apart', 'worlds/printing'], about='''Files, if a disk is what most programs take it for: a lens for each name, which gives back what was put.

file(N) is the lens of the file with the name N. load gives what is in it, save puts something else there, add puts more at its end. These are the
laws that a program relies on when it saves something and loads it later. That Linux keeps them is assumed, not proved: no other program
writes to the file, no two names lead to one file, the disk is not full, and the program may use the file.''', axioms='''
        file_keeps  : fit(file(N), A) = A
        do_load     : do(loading, pair(S, A)) = pair(S, S)
        do_save     : do(saving, pair(S, A)) = pair(A, nothing)''', defs='''
        load        : load(N, D) = answer(through(file(N), loading), D, nothing)
        save        : save(N, A, D) = state_after(through(file(N), saving), D, A)
        add         : add(N, A, D) = state_after(through(file(N), say), D, A)''', goals='''
        load_is     : load(N, D) = get(file(N), D)
        save_is     : save(N, A, D) = put(file(N), A, D)
        load_saved  : load(N, save(N, A, D)) = A
        save_last   : save(N, B, save(N, A, D)) = save(N, B, D)
        save_loaded : save(N, A, save(N, load(N, D), D)) = save(N, A, D)
        load_added  : load(N, add(N, A, D)) = join(load(N, D), A)
        add_saved   : add(N, B, save(N, A, D)) = save(N, join(A, B), D)
        add_twice   : add(N, B, add(N, A, D)) = add(N, join(A, B), D)
        add_new     : add(N, A, save(N, empty, D)) = save(N, A, D)''', use_for={'load_is': 'add_def answer_def both_get_def both_put_def clean_def clean_put clean_turn do_after do_after_text do_aside do_beside do_kept do_load do_neat do_print_both do_pure do_save do_say do_stay do_through empty_join file_keeps first_pair fit_fit fit_get get_clean get_past get_past_one get_put join_empty join_group left_pair load_def put_fit put_last put_turn right_pair save_def second_pair state_after_def', 'save_is': 'add_def answer_def both_get_def both_put_def clean_def clean_put clean_turn do_after do_after_text do_aside do_beside do_kept do_load do_neat do_print_both do_pure do_save do_say do_stay do_through empty_join file_keeps first_pair fit_fit fit_get get_clean get_past get_past_one get_put join_empty join_group left_pair load_def put_fit put_last put_turn right_pair save_def second_pair state_after_def', 'load_saved': 'add_def answer_def both_get_def both_put_def clean_def clean_put clean_turn do_after do_after_text do_aside do_beside do_kept do_load do_neat do_print_both do_pure do_save do_say do_stay do_through empty_join file_keeps first_pair fit_fit fit_get get_clean get_past get_past_one get_put join_empty join_group left_pair load_def put_fit put_last put_turn right_pair save_def second_pair state_after_def', 'save_last': 'add_def answer_def both_get_def both_put_def clean_def clean_put clean_turn do_after do_after_text do_aside do_beside do_kept do_load do_neat do_print_both do_pure do_save do_say do_stay do_through empty_join file_keeps first_pair fit_fit fit_get get_clean get_past get_past_one get_put join_empty join_group left_pair load_def put_fit put_last put_turn right_pair save_def second_pair state_after_def', 'save_loaded': 'add_def answer_def both_get_def both_put_def clean_def clean_put clean_turn do_after do_after_text do_aside do_beside do_kept do_load do_neat do_print_both do_pure do_save do_say do_stay do_through empty_join file_keeps first_pair fit_fit fit_get get_clean get_past get_past_one get_put join_empty join_group left_pair load_def put_fit put_last put_turn right_pair save_def second_pair state_after_def', 'load_added': 'add_def answer_def both_get_def both_put_def clean_def clean_put clean_turn do_after do_after_text do_aside do_beside do_kept do_load do_neat do_print_both do_pure do_save do_say do_stay do_through empty_join file_keeps first_pair fit_fit fit_get get_clean get_past get_past_one get_put join_empty join_group left_pair load_def put_fit put_last put_turn right_pair save_def second_pair state_after_def', 'add_saved': 'add_def answer_def both_get_def both_put_def clean_def clean_put clean_turn do_after do_after_text do_aside do_beside do_kept do_load do_neat do_print_both do_pure do_save do_say do_stay do_through empty_join file_keeps first_pair fit_fit fit_get get_clean get_past get_past_one get_put join_empty join_group left_pair load_def put_fit put_last put_turn right_pair save_def second_pair state_after_def', 'add_twice': 'add_def answer_def both_get_def both_put_def clean_def clean_put clean_turn do_after do_after_text do_aside do_beside do_kept do_load do_neat do_print_both do_pure do_save do_say do_stay do_through empty_join file_keeps first_pair fit_fit fit_get get_clean get_past get_past_one get_put join_empty join_group left_pair load_def put_fit put_last put_turn right_pair save_def second_pair state_after_def', 'add_new': 'add_def answer_def both_get_def both_put_def clean_def clean_put clean_turn do_after do_after_text do_aside do_beside do_kept do_load do_neat do_print_both do_pure do_save do_say do_stay do_through empty_join file_keeps first_pair fit_fit fit_get get_clean get_past get_past_one get_put join_empty join_group left_pair load_def put_fit put_last put_turn right_pair save_def second_pair state_after_def'})
CASES['worlds/talk'] = dict(constant='nothing', on=['worlds/imitates'], about='''A program and the world as two that talk: the program gives a request, and the world gives an answer.

The state of both is the pair of theirs. Neither sees the state of the other: the program is a step through mine, the world one through theirs, and
a round is one after the other. If one world imitates another then so does a round with it, for every program P: round_same is the axiom of
worlds/imitates for rounds. So what is shown with a small world, such as a list of the answers to come, holds for any larger world that it
stands for: a file, a person, or a computer on the other side of a network.''', axioms='''
        do_round    : do(round(P, Q), pair(T, A)) = pair(pair(first(do(P, pair(first(T), A))), first(do(Q, pair(second(T), second(do(P, pair(first(T), A))))))), second(do(Q, pair(second(T), second(do(P, pair(first(T), A)))))))
        do_right    : do(on_right(F), T) = pair(first(T), do(F, second(T)))
        get_mine    : get(mine, T) = first(T)
        get_theirs  : get(theirs, T) = second(T)
        put_mine    : put(mine, A, T) = pair(A, second(T))
        put_theirs  : put(theirs, A, T) = pair(first(T), A)''', defs='''''', goals='''
        round_steps : do(round(P, Q), pair(T, A)) = do(after(through(mine, P), through(theirs, Q)), pair(T, A))
        round_same  : do(round(P, small(X)), pair(do(on_right(seen(X)), T), A)) = pair(do(on_right(seen(X)), first(do(round(P, large(X)), pair(T, A)))), second(do(round(P, large(X)), pair(T, A))))
        round_answer : answer(round(P, small(X)), do(on_right(seen(X)), T), A) = answer(round(P, large(X)), T, A)
        round_program : first(state_after(round(P, small(X)), do(on_right(seen(X)), T), A)) = first(state_after(round(P, large(X)), T, A))''', use_for={'round_steps': 'do_after do_stay do_pure do_beside do_aside do_neat first_pair second_pair do_round do_right do_through get_mine get_theirs put_mine put_theirs', 'round_same': 'do_after do_stay do_pure do_beside do_aside do_neat first_pair second_pair do_round do_right imitates', 'round_answer': 'round_same answer_def state_after_def first_pair second_pair do_right', 'round_program': 'round_same answer_def state_after_def first_pair second_pair do_right'})

CASES['algebra/sums'] = dict(constant='zero', on=['algebra/group'], about='''Sums of any length. The length is a wire, so one theorem holds for every length.

A function of whole numbers is a value like any other: at(F, I) is its value at I, and total(F, N) is at(F, 0) + ... + at(F, N - 1). Functions are added and
multiplied place by place. A matrix is a function that gives rows, and a row is a function too, so total(M, N) is a sum of rows. mul need not commute.

Induction is an equation here (steps_make): a function is its first value and the sum of its steps, F(N) = F(0) + (F(1) - F(0)) + ... + (F(N) - F(N - 1)).
Two functions with the same first value and the same steps are the same. places_make says that a function is known by its values: apart(F, G) is a place
where F and G differ, if there is one.''', axioms='''
        mul_group   : mul(mul(A, B), C) = mul(A, mul(B, C))
        mul_add     : mul(A, add(B, C)) = add(mul(A, B), mul(A, C))
        add_mul     : mul(add(A, B), C) = add(mul(A, C), mul(B, C))
        at_add      : at(add(F, G), I) = add(at(F, I), at(G, I))
        at_mul      : at(mul(F, G), I) = mul(at(F, I), at(G, I))
        at_flat     : at(flat(A), I) = A
        at_later    : at(later(F), I) = at(F, next(I))
        total_none  : total(F, none) = zero
        total_next  : total(F, next(N)) = add(total(F, N), at(F, N))
        at_totals   : at(totals(F), N) = total(F, N)
        steps_make  : at(F, N) = add(at(F, none), total(add(later(F), neg(F)), N))
        same_self   : same(A, A) = yes
        pick_yes    : pick(yes, A, B) = A
        places_make : pick(same(at(F, apart(F, G)), at(G, apart(F, G))), G, F) = F''', defs='''''', goals='''
        at_zero     : at(zero, I) = zero
        at_neg      : at(neg(F), I) = neg(at(F, I))
        mul_zero    : mul(A, zero) = zero
        zero_mul    : mul(zero, A) = zero
        later_add   : later(add(F, G)) = add(later(F), later(G))
        later_totals : later(totals(F)) = add(totals(F), F)
        flat_mul    : flat(mul(A, B)) = mul(flat(A), flat(B))
        flat_add    : flat(add(A, B)) = add(flat(A), flat(B))
        add_twice_neg : add(add(A, B), neg(A)) = B
        zero_later  : later(zero) = zero
        total_zero  : total(zero, N) = zero
        both_none   : at(add(totals(F), totals(G)), none) = zero
        both_steps  : add(later(add(totals(F), totals(G))), neg(add(totals(F), totals(G)))) = add(F, G)
        total_add   : total(add(F, G), N) = add(total(F, N), total(G, N))''', use_for={
        'at_zero': 'at_add add_zero add_neg add_assoc add_turn', 'at_neg': 'at_add at_zero add_neg add_assoc add_zero add_turn zero_add',
        'mul_zero': 'mul_add add_zero add_neg add_assoc add_turn', 'zero_mul': 'add_mul add_zero add_neg add_assoc add_turn',
        'later_add': 'places_make same_self pick_yes at_later at_add', 'later_totals': 'places_make same_self pick_yes at_later at_add at_totals total_next',
        'flat_mul': 'places_make same_self pick_yes at_flat at_mul', 'flat_add': 'places_make same_self pick_yes at_flat at_add',
        'both_none': 'at_add at_totals total_none zero_add', 'both_steps': 'later_add later_totals neg_add add_four add_neg add_zero add_assoc add_turn zero_add add_twice_neg',
        'add_twice_neg': 'add_assoc add_turn add_neg add_zero zero_add',
        'total_zero': 'steps_make at_zero zero_later add_neg zero_add add_zero neg_zero', 'zero_later': 'places_make same_self pick_yes at_zero at_later',
        'total_add': 'steps_make at_add at_totals both_none both_steps zero_add'})
CASES['algebra/additive'] = dict(constant='zero', on=['algebra/sums'], about='''Additive maps and sums: a map that keeps the sum of two values keeps a sum of any length (on_total).

L is a wire that stands for any additive map, and on(L, A) is what it gives. This is the only induction: that a factor can be taken out of a sum, that a sum of
rows is summed place by place, and that two sums can change places are the same theorem for four maps. That sum_to(N) is an additive map is
total_add, which algebra/sums proves.''', axioms='''
        on_add      : on(L, add(A, B)) = add(on(L, A), on(L, B))
        at_each     : at(each(L, F), I) = on(L, at(F, I))
        on_times    : on(times(C), A) = mul(C, A)
        on_timed    : on(timed(C), A) = mul(A, C)
        on_place    : on(place(I), F) = at(F, I)
        on_sum_to   : on(sum_to(N), F) = total(F, N)''', defs='''''', goals='''
        on_zero     : on(L, zero) = zero
        each_add    : each(L, add(F, G)) = add(each(L, F), each(L, G))
        later_each  : later(each(L, F)) = each(L, later(F))
        each_times_at : at(each(times(C), F), I) = at(mul(flat(C), F), I)
        each_times  : each(times(C), F) = mul(flat(C), F)
        each_timed_at : at(each(timed(C), F), I) = at(mul(F, flat(C)), I)
        each_timed  : each(timed(C), F) = mul(F, flat(C))
        sums_none   : at(each(L, totals(F)), none) = zero
        sums_steps  : add(later(each(L, totals(F))), neg(each(L, totals(F)))) = each(L, F)
        on_total    : on(L, total(F, N)) = total(each(L, F), N)
        times_total : mul(C, total(F, N)) = total(mul(flat(C), F), N)
        total_times : mul(total(F, N), C) = total(mul(F, flat(C)), N)
        at_total    : at(total(M, N), I) = total(each(place(I), M), N)
        total_turn  : total(total(M, N), K) = total(each(sum_to(K), M), N)''', use_for={
        'on_zero': 'on_add add_zero add_neg add_assoc add_turn', 'each_add': 'places_make same_self pick_yes on_add at_each at_add', 'later_each': 'places_make same_self pick_yes at_later at_each',
        'sums_none': 'at_each at_totals total_none on_zero', 'sums_steps': 'later_each later_totals each_add add_twice_neg', 'on_total': 'steps_make at_each at_totals sums_none sums_steps zero_add',
        'each_times_at': 'at_each on_times at_mul at_flat', 'each_times': 'places_make same_self pick_yes each_times_at', 'each_timed_at': 'at_each on_timed at_mul at_flat', 'each_timed': 'places_make same_self pick_yes each_timed_at',
        'times_total': 'on_total on_times each_times', 'total_times': 'on_total on_timed each_timed', 'at_total': 'on_total on_place', 'total_turn': 'on_total on_sum_to'})
CASES['matrices/products'] = dict(constant='zero', on=['algebra/additive'], about='''The product of two matrices, of any size, with entries from any ring. The entries may be matrices.

blend(N, U, B) is the row U times the matrix B: U(0) times row 0 of B, and so on up to row N - 1, added. Row I of a product is row I of the first matrix times
the second (at_product). product_cell is the formula of the textbooks for one entry.''', axioms='''
        at_spread   : at(spread(U), I) = flat(at(U, I))
        at_product  : at(product(N, A, B), I) = blend(N, at(A, I), B)''', defs='''
        blend       : blend(N, U, B) = total(mul(spread(U), B), N)''', goals='''
        spread_add  : spread(add(U, V)) = add(spread(U), spread(V))
        spread_flat_at : at(spread(mul(flat(C), U)), I) = at(mul(flat(flat(C)), spread(U)), I)
        spread_flat : spread(mul(flat(C), U)) = mul(flat(flat(C)), spread(U))
        blend_add   : blend(N, add(U, V), B) = add(blend(N, U, B), blend(N, V, B))
        blend_flat  : blend(N, mul(flat(C), U), B) = mul(flat(C), blend(N, U, B))
        spread_place_at : at(each(place(J), mul(spread(U), B)), I) = at(mul(U, each(place(J), B)), I)
        spread_place : each(place(J), mul(spread(U), B)) = mul(U, each(place(J), B))
        blend_cell  : at(blend(N, U, B), J) = total(mul(U, each(place(J), B)), N)
        product_cell : at(at(product(N, A, B), I), J) = total(mul(at(A, I), each(place(J), B)), N)
        blend_add_to : blend(N, U, add(B, C)) = add(blend(N, U, B), blend(N, U, C))
        product_add_at : at(product(N, A, add(B, C)), I) = at(add(product(N, A, B), product(N, A, C)), I)
        product_add : product(N, A, add(B, C)) = add(product(N, A, B), product(N, A, C))
        add_product_at : at(product(N, add(A, B), C), I) = at(add(product(N, A, C), product(N, B, C)), I)
        add_product : product(N, add(A, B), C) = add(product(N, A, C), product(N, B, C))''', use_for={
        'spread_add': 'places_make same_self pick_yes at_spread at_add flat_add', 'spread_flat_at': 'at_spread at_mul at_flat flat_mul', 'spread_flat': 'places_make same_self pick_yes spread_flat_at', 'blend_add': 'blend_def spread_add add_mul total_add',
        'blend_flat': 'blend_def spread_flat mul_group times_total', 'spread_place_at': 'at_each on_place at_mul at_spread at_flat', 'spread_place': 'places_make same_self pick_yes spread_place_at', 'blend_cell': 'blend_def at_total spread_place',
        'product_cell': 'at_product blend_cell', 'blend_add_to': 'blend_def mul_add total_add', 'product_add_at': 'at_product at_add blend_add_to', 'product_add': 'places_make same_self pick_yes product_add_at', 'add_product_at': 'at_product at_add blend_add', 'add_product': 'places_make same_self pick_yes add_product_at'})
CASES['matrices/three'] = dict(constant='zero', on=['matrices/products'], about='''(A B) C = A (B C), for matrices of any size over any ring.

blend_by(N, C) is the map from a row U to U times C. That it is additive is blend_add, which matrices/products proves. So a row
of A times B times C is on_total once more, and there is no induction here.''', axioms='''
        on_blend_by : on(blend_by(N, C), U) = blend(N, U, C)''', defs='''''', goals='''
        each_blend_at : at(each(blend_by(N, C), mul(spread(U), B)), I) = at(mul(spread(U), product(N, B, C)), I)
        each_blend  : each(blend_by(N, C), mul(spread(U), B)) = mul(spread(U), product(N, B, C))
        blend_blend : blend(N, blend(K, U, B), C) = blend(K, U, product(N, B, C))
        product_group_at : at(product(N, product(K, A, B), C), I) = at(product(K, A, product(N, B, C)), I)
        product_group : product(N, product(K, A, B), C) = product(K, A, product(N, B, C))''', use_for={
        'each_blend_at': 'at_each on_blend_by at_mul at_spread blend_flat at_product', 'each_blend': 'places_make same_self pick_yes each_blend_at', 'blend_blend': 'blend_def on_blend_by on_total each_blend', 'product_group_at': 'at_product blend_blend', 'product_group': 'places_make same_self pick_yes product_group_at'})


