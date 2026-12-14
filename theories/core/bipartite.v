From mathcomp Require Import all_boot.
From GraphTheory Require Import preliminaries digraph sgraph distance connectivity.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Bipartite Graphs

A simple graph is bipartite if it has a [bipartition] (defined in
[connectivity.v]), i.e., a set [A] such that every edge has exactly one
end in [A]. We show that this is the case if and only if the graph has
no cycle of odd length ([bipartite_ucycle], [bipartite_cycle]). The
implication from left to right is [bipartition_cycle]. For the converse,
we put in [A] the vertices at odd distance from the root of their
connected component. *)

(** ** Odd closed walks contain odd cycles *)

Section OddCycle.
Variables (T : eqType) (e : rel T).

(** A closed walk ([cycle]) of odd length contains a cycle without repeated
vertices ([ucycle]) of odd length. *)

Lemma cycle_split x s1 s2 :
  cycle e (x :: s1 ++ x :: s2) = cycle e (x :: s1) && cycle e (x :: s2).
Proof. by rewrite /= rcons_cat cat_path /= !rcons_path andbA. Qed.

Lemma not_uniq_cycle s : ~~ uniq s ->
  exists x s1 s2,
    cycle e s = cycle e (x :: s1 ++ x :: s2) /\ size s = (size s1 + size s2).+2.
Proof.
case: s => // y s /(uniqPn y) [i [j [lt_ij lt_js Eij]]].
have lt_is : i < size (y :: s) by exact: ltn_trans lt_js.
set t := y :: s in lt_is lt_js Eij *.
have x_in : nth y t i \in drop i.+1 t ++ take i t.
  rewrite mem_cat Eij -(subnKC lt_ij) -nth_drop mem_nth //.
  by rewrite size_drop ltn_sub2r // (leq_ltn_trans lt_ij).
have [s1 [s2 E]] :
    exists s1 s2, drop i.+1 t ++ take i t = s1 ++ nth y t i :: s2.
  by case/splitPr: x_in => s1 s2; exists s1, s2.
exists (nth y t i), s1, s2; split.
- by rewrite -E -cat_cons -drop_nth // cycle_catC cat_take_drop.
- have := congr1 size E; rewrite !size_cat /= size_drop size_take lt_is.
  by rewrite subnK // addnS => <-.
Qed.

Lemma odd_cycle_ucycle s : cycle e s -> odd (size s) ->
  exists2 s', ucycle e s' & odd (size s').
Proof.
have [n] := ubnP (size s); elim: n s => // n IH s /ltnSE le_sn cyc_s odd_s.
have [Us|/not_uniq_cycle [x [s1 [s2 [E Es]]]]] := boolP (uniq s).
  by exists s; rewrite /ucycle ?cyc_s.
rewrite E cycle_split in cyc_s; case/andP: cyc_s => cyc1 cyc2.
rewrite Es /= addnC oddD negbK in odd_s.
have [odd1|odd2] : odd (size (x :: s1)) \/ odd (size (x :: s2)).
  rewrite /=; case: (odd (size s1)) (odd (size s2)) odd_s => -[] //= _;
  by [left | right].
- by apply: IH odd1 => //; apply: leq_trans le_sn; rewrite Es /= !ltnS leq_addr.
- by apply: IH odd2 => //; apply: leq_trans le_sn; rewrite Es /= !ltnS leq_addl.
Qed.

End OddCycle.

(** ** Bipartite graphs are the graphs without odd cycles *)

Section Bipartite.
Variable G : sgraph.
Implicit Types (x y : G).

(** If there is no odd cycle, the vertices at odd distance from the root of
their component form a bipartition. *)

Lemma bipartition_dist :
  (forall s : seq G, ucycle (--) s -> ~~ odd (size s)) ->
  bipartition [set x : G | odd (dist (root (--) x) x)].
Proof.
move=> no_odd x y xy; rewrite !inE.
have /(rootP (@sconnect_sym G)) -> : connect (--) x y by exact: connect1.
set r := root (--) y.
have [p _ Ep] : exists2 p : Path r x, irred p & size (tail p) = dist r x.
  apply: shortest_path; rewrite sconnect_sym.
  by rewrite (connect_trans (connect1 xy)) ?connect_root.
have [q _ Eq] : exists2 q : Path r y, irred q & size (tail q) = dist r y.
  by apply: shortest_path; rewrite sconnect_sym connect_root.
pose W := pcat p (pcat (edgep xy) (prev q)).
have cW : cycle (--) (tail W).
  by have /andP[pW /eqP lW] := valP W; rewrite (cycle_path r) lW.
have : ~~ odd (size (tail W)).
  by apply/negP => /(odd_cycle_ucycle cW) [s /no_odd/negP].
rewrite /tail /= !size_cat /= size_rev size_belast -/(tail p) -/(tail q) Ep Eq.
by rewrite addnS /= oddD; case: (odd _) (odd _) => -[].
Qed.

Theorem bipartite_ucycle :
  (exists A : {set G}, bipartition A) <->
  (forall s : seq G, ucycle (--) s -> ~~ odd (size s)).
Proof.
split=> [[A bipA] s /andP[cyc_s _]|/bipartition_dist bipA].
- exact: bipartition_cycle bipA cyc_s.
- by exists [set x : G | odd (dist (root (--) x) x)].
Qed.

Theorem bipartite_cycle :
  (exists A : {set G}, bipartition A) <->
  (forall s : seq G, cycle (--) s -> ~~ odd (size s)).
Proof.
split=> [[A bipA] s|no_odd]; first exact: bipartition_cycle bipA.
by apply/bipartite_ucycle => s /andP[cyc_s _]; exact: no_odd.
Qed.

End Bipartite.
