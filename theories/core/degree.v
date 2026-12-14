From mathcomp Require Import all_boot.
From GraphTheory Require Import preliminaries digraph sgraph.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Degrees in Simple Graphs

The degree of a vertex [x] is the size of its open neighborhood
[N(x)]. We define the minimum degree [δ(G)] and the maximum degree
[Δ(G)] of a simple graph. Both are [0] on the empty graph. *)

Section Degree.
Variable G : sgraph.
Implicit Types (x y : G).

Definition deg x := #|N(x)|.

Definition mindeg := \big[minn/#|G|]_(x : G) deg x.

Definition maxdeg := \max_(x : G) deg x.

Lemma deg_lt_card x : deg x < #|G|.
Proof.
rewrite /deg -[#|G|]cardsT; apply/proper_card/properP; split => //.
by exists x; rewrite ?inE ?sg_irrefl.
Qed.

Lemma geq_mindeg x : mindeg <= deg x.
Proof.
rewrite /mindeg; elim: (index_enum G) (mem_index_enum x) => //= y s IH.
rewrite big_cons inE => /predU1P[->|/IH]; first exact: geq_minl.
by apply: leq_trans; exact: geq_minr.
Qed.

Lemma eq_mindeg : 0 < #|G| -> {x | mindeg = deg x}.
Proof.
move=> /card_gt0P/sigW [x0 _].
case: (arg_minnP deg (isT : predT x0)) => x _ min_x.
exists x; apply/eqP; rewrite eqn_leq geq_mindeg /=.
rewrite /mindeg; elim/big_ind: _ => [|m n|y _]; first exact: ltnW (deg_lt_card x).
- by rewrite leq_min => -> ->.
- exact: min_x.
Qed.

Lemma leq_maxdeg x : deg x <= maxdeg.
Proof. exact: leq_bigmax. Qed.

Lemma eq_maxdeg : 0 < #|G| -> {x | maxdeg = deg x}.
Proof. exact: eq_bigmax. Qed.

Lemma maxdeg_lt_card : 0 < #|G| -> maxdeg < #|G|.
Proof. by case/eq_maxdeg => x ->; exact: deg_lt_card. Qed.

Lemma mindeg_le_maxdeg : mindeg <= maxdeg.
Proof.
case: (posnP #|G|) => [G0|/eq_mindeg [x ->]]; last exact: leq_maxdeg.
rewrite /mindeg (eq_bigl xpred0) ?big_pred0_eq ?G0 //.
by move=> x; have := card0_eq G0 x.
Qed.

(** The handshake lemma and its corollary *)

Lemma sum_deg : \sum_(x in G) deg x = 2 * #|E(G)|.
Proof. by rewrite edges_sum_degrees. Qed.

Lemma even_card_odd_deg : ~~ odd #|[set x | odd (deg x)]|.
Proof.
suff -> : odd #|[set x | odd (deg x)]| = odd (\sum_(x in G) deg x).
  by rewrite sum_deg mul2n odd_double.
rewrite -sum1_card big_mkcond /=.
elim/big_ind2: _ => // [m1 m2 n1 n2 E1 E2|x _]; first by rewrite !oddD E1 E2.
by rewrite inE; case: ifP.
Qed.

End Degree.

Notation "δ( G )" := (mindeg G) (format "δ( G )").
Notation "Δ( G )" := (maxdeg G) (format "Δ( G )").
