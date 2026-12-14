From mathcomp Require Import all_boot.
From GraphTheory Require Import preliminaries digraph mgraph.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Euler's Theorem for Multigraphs

We view a multigraph as undirected: an edge [e] joins its two ends
[endpoint b e] and [endpoint (~~ b) e]. The degree [mdeg x] of a
vertex [x] counts the ends of edges at [x], so a loop at [x] counts
twice, and the degrees sum up to twice the number of edges
([sum_mdeg]). *)

Section Euler.
Variables (Lv Le : Type) (G : graph Lv Le).
Implicit Types (x y z : G) (e : edge G) (w : seq (edge G)).

(** ** Degrees *)

(** number of ends of [e] at [x] *)
Definition ends_at x e := \sum_(b : bool) (endpoint b e == x).

Definition mdeg x := \sum_(e : edge G) ends_at x e.

Lemma ends_atE b e x :
  ends_at x e = (endpoint b e == x) + (endpoint (~~ b) e == x).
Proof. by rewrite /ends_at big_bool; case: b => //; rewrite addnC. Qed.

Lemma ends_at_gt0 x e : (0 < ends_at x e) = incident x e.
Proof.
rewrite /ends_at big_bool addn_gt0 !lt0b.
apply/orP/existsP => [[]|[[] ->]];
  by [exists true | exists false | right | left].
Qed.

Lemma sum_mdeg : \sum_(x in G) mdeg x = 2 * #|edge G|.
Proof.
have s1 y : \sum_(x in G) (y == x) = 1.
  by rewrite (bigD1 y) //= eqxx big1 // => x; rewrite eq_sym => /negbTE->.
rewrite exchange_big -sum1_card big_distrr /=; apply: eq_bigr => e _.
by rewrite exchange_big /= big_bool muln1 !s1.
Qed.

Lemma even_card_odd_mdeg : ~~ odd #|[set x | odd (mdeg x)]|.
Proof.
suff -> : odd #|[set x | odd (mdeg x)]| = odd (\sum_(x in G) mdeg x).
  by rewrite sum_mdeg mul2n odd_double.
rewrite -sum1_card big_mkcond /=.
elim/big_ind2: _ => // [m1 m2 n1 n2 E1 E2|x _]; first by rewrite !oddD E1 E2.
by rewrite inE; case: ifP.
Qed.

End Euler.
