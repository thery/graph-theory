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
([sum_mdeg]).

An undirected walk [uwalk x y w] from [x] to [y] is a sequence of
edges, each traversed in either direction (the walks [walk] of
[mgraph.v] follow the direction of the edges). An Euler trail
[euler_trail x y w] from [x] to [y] uses every edge exactly once; an
Euler circuit [euler_circuit x w] is a closed Euler trail. The
vertices of odd degree are then the ends of the trail if they differ,
and none otherwise ([euler_trail_odd]), and every edge can be reached
from [x] ([euler_trail_reach]). *)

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

(** ** Undirected walks *)

Fixpoint uwalk x y w :=
  if w is e :: w' then
    [exists b, (endpoint b e == x) && uwalk (endpoint (~~ b) e) y w']
  else x == y.

Lemma uwalk_cat x y z w1 w2 :
  uwalk x y w1 -> uwalk y z w2 -> uwalk x z (w1 ++ w2).
Proof.
elim: w1 x => [x /eqP-> //|e w1 IH x /= /existsP[b /andP[ebx w1W]] w2W].
by apply/existsP; exists b; rewrite ebx (IH _ w1W).
Qed.

Lemma uwalk1 b e : uwalk (endpoint b e) (endpoint (~~ b) e) [:: e].
Proof. by apply/existsP; exists b; rewrite !eqxx. Qed.

Lemma uwalk_odd x y w z :
  uwalk x y w -> odd (\sum_(e <- w) ends_at z e) = (x == z) (+) (y == z).
Proof.
elim: w x => [x /eqP-> | e w IH x /existsP[b /andP[/eqP<- /IH]]].
  by rewrite big_nil addbb.
by rewrite big_cons oddD (ends_atE b) oddD !oddb => ->; rewrite -addbA addKb.
Qed.

Lemma uwalk_split x y v w : uwalk x y w -> (x == v) || has (incident v) w ->
  exists w1 w2, [/\ w = w1 ++ w2, uwalk x v w1 & uwalk v y w2].
Proof.
elim: w x => [x /eqP-> /=|e w IH x /= /existsP[b /andP[ebx wW]]].
  by rewrite orbF => /eqP->; exists [::], [::]; rewrite /= eqxx.
have [<- _|xNv /= vw] := eqVneq x v.
  exists [::], (e :: w); split; rewrite /= ?eqxx //.
  by apply/existsP; exists b; rewrite ebx.
have {}vw : (endpoint (~~ b) e == v) || has (incident v) w.
  case/orP: vw => [/existsP[b' /eqP ev]|-> //]; last by rewrite orbT.
  have [bb|bNb] := eqVneq b' b.
    by move: xNv; rewrite -ev bb (eqP ebx) eqxx.
  have -> : ~~ b = b' by move: (b) (b') bNb => [] [].
  by rewrite ev eqxx.
have [w1 [w2 [-> W1 W2]]] := IH _ wW vw.
by exists (e :: w1), w2; split=> //; apply/existsP; exists b; rewrite ebx.
Qed.

(** ** Euler trails *)

(** An Euler trail uses every edge exactly once. *)
Definition euler_trail x y w := uwalk x y w && perm_eq w (enum (edge G)).

Definition euler_circuit x w := euler_trail x x w.

Lemma euler_trail_odd x y w z :
  euler_trail x y w -> odd (mdeg z) = (x == z) (+) (y == z).
Proof.
by case/andP => wW wE; rewrite -(uwalk_odd z wW) /mdeg (perm_big _ wE) big_enum.
Qed.

Lemma euler_trail_reach x y w e :
  euler_trail x y w -> exists p, uwalk x (source e) p.
Proof.
case/andP => wW wE; have ew : e \in w by rewrite (perm_mem wE) mem_enum.
have eS : (x == source e) || has (incident (source e)) w.
  by apply/orP; right; apply/hasP; exists e => //; apply/existsP; exists false.
by have [p [_ [_ pW _]]] := uwalk_split wW eS; exists p.
Qed.

End Euler.
