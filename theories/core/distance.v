From mathcomp Require Import all_boot.
From GraphTheory Require Import preliminaries digraph sgraph degree.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Distance and Diameter

The distance [dist x y] between two vertices of a simple graph is the
length of a shortest [xy]-path. Shortest paths are irredundant, so we
minimize over the finite type [IPath x y]. If [x] and [y] are not
connected, then [dist x y] is [#|G|]; otherwise it is smaller (see
[dist_lt_card]). The diameter [diam G] is the largest distance between
two vertices of [G]. *)

Section Distance.
Variable G : sgraph.
Implicit Types (x y z : G).

Definition dist x y := \big[minn/#|G|]_(p : IPath x y) size (tail p).

Lemma irred_size_lt x y (p : Path x y) : irred p -> size (tail p) < #|G|.
Proof. move=> Ip; exact: upath_size (irred_upath Ip). Qed.

Lemma dist_le_card x y : dist x y <= #|G|.
Proof. exact: bigminn_le_id. Qed.

Lemma dist_le x y (p : Path x y) : dist x y <= size (tail p).
Proof.
case: p => p pth_p; case/pathp_shorten: (pth_p) => p' [pth_p' uniq_p' sub_p'].
have Up : upath x y p' by rewrite /upath uniq_p'.
pose q := Build_IPath (upath_irred Up).
rewrite /dist (leq_trans (geq_bigminn_cond _ _ (isT : predT q))) //=.
by apply: uniq_leq_size sub_p'; case/andP: uniq_p'.
Qed.

Lemma dist_disconnected x y : ~~ connect (--) x y -> dist x y = #|G|.
Proof.
move=> Nxy; rewrite /dist (eq_bigl xpred0) ?big_pred0_eq // => p.
by apply: contraNF Nxy => _; exact: Path_connect p.
Qed.

Lemma shortest_path x y :
  connect (--) x y -> exists2 p : Path x y, irred p & size (tail p) = dist x y.
Proof.
case/connect_irredP => p Ip; rewrite /dist.
have [q _ ->] := eq_bigminn_cond (F := fun q : IPath x y => size (tail q))
  (isT : predT (Build_IPath Ip)) (ltnW (irred_size_lt Ip)).
by exists (ival q).
Qed.

(** Case analysis on [dist x y]: the length of an irredundant path, or
[#|G|] if [x] and [y] are not connected. *)

Variant dist_spec x y : bool -> nat -> Prop :=
| DistPath (p : Path x y) of irred p : dist_spec x y true (size (tail p))
| DistNone : dist_spec x y false #|G|.

Lemma distP x y : dist_spec x y (connect (--) x y) (dist x y).
Proof.
case: (boolP (connect (--) x y)) => [|/dist_disconnected ->]; last exact: DistNone.
by case/shortest_path => p Ip <-; exact: DistPath.
Qed.

Lemma dist_lt_card x y : (dist x y < #|G|) = connect (--) x y.
Proof. by case: distP => [p /irred_size_lt|]; rewrite ?ltnn. Qed.

Lemma distxx x : dist x x = 0.
Proof. by apply/eqP; rewrite -leqn0; exact: dist_le (idp x). Qed.

Lemma dist_eq0 x y : (dist x y == 0) = (x == y).
Proof.
have [->|xNy] := eqVneq x y; first by rewrite distxx.
case: distP => [[[|//] pxy] _|]; first by rewrite (pathp_nil pxy) eqxx in xNy.
by apply/negbTE; rewrite -lt0n; apply/card_gt0P; exists x.
Qed.

Lemma distC x y : dist x y = dist y x.
Proof.
suff W u v : dist v u <= dist u v by apply/eqP; rewrite eqn_leq !W.
case: (distP u v) => [p _|]; last exact: dist_le_card.
by apply: leq_trans (dist_le (prev p)) _; rewrite /tail /= size_rev size_belast.
Qed.

Lemma dist_triangle x y z : dist x z <= dist x y + dist y z.
Proof.
have le_xz := dist_le_card x z.
case: (distP x y) => [p _|]; last by rewrite (leq_trans le_xz) ?leq_addr.
case: (distP y z) => [q _|]; last by rewrite (leq_trans le_xz) ?leq_addl.
by apply: leq_trans (dist_le (pcat p q)) _; rewrite /tail /= size_cat.
Qed.

Lemma dist_eq1 x y : (dist x y == 1) = x -- y.
Proof.
apply/idP/idP => [|xy]; last first.
  by rewrite eqn_leq (dist_le (edgep xy)) lt0n dist_eq0 sg_edgeNeq.
have [<-|xNy] := eqVneq x y; first by rewrite distxx.
case: distP => [[[|z [|//]] pxy] //= _|G1].
  by move: pxy; rewrite pathp_cons => /andP[xz /pathp_nil <-].
have /card_le1_eqP xy : #|G| <= 1 by rewrite (eqP G1).
by rewrite (xy x y) ?eqxx in xNy.
Qed.

(** The vertices of a shortest path from [x] to [y] are closer to [x]
than [y], strictly unless they are [y]. *)

Lemma dist_mem_shortest x y (p : Path x y) z :
  size (tail p) = dist x y -> z \in p -> dist x z + (z != y) <= dist x y.
Proof.
move=> <- /psplitP [p1 p2]; rewrite /tail /= size_cat leq_add ?dist_le //.
case: p2 => -[|u s] pzy /=; last by case: (z != y).
by rewrite (pathp_nil pzy) eqxx.
Qed.

(** Every vertex [y != x] connected to [x] has a neighbor one step closer
to [x]. *)

Lemma dist_parent x y :
  connect (--) x y -> x != y -> exists2 z, y -- z & (dist x z).+1 = dist x y.
Proof.
rewrite sconnect_sym eq_sym => /shortest_path [p _ Ep] yNx.
have [z [yz [p' [Ep' _]]]] := splitL p yNx; exists z => //.
rewrite ![dist x _]distC; apply/eqP; rewrite eqn_leq -{1}Ep Ep' /tail /= ltnS.
rewrite dist_le /=; apply: leq_trans (dist_triangle y z x) _.
by rewrite (eqP (_ : dist y z == 1)) ?dist_eq1.
Qed.

Definition diam := \max_(x : G) \max_(y : G) dist x y.

Lemma dist_le_diam x y : dist x y <= diam.
Proof. exact: leq_trans (leq_bigmax y) (leq_bigmax x). Qed.

Lemma diam_leqP n : reflect (forall x y, dist x y <= n) (diam <= n).
Proof.
apply: (iffP idP) => [le_n x y|le_n]; first exact: leq_trans (dist_le_diam x y) _.
by apply/bigmax_leqP => x _; apply/bigmax_leqP => y _.
Qed.

Lemma eq_diam : 0 < #|G| -> exists x y, diam = dist x y.
Proof.
move=> G_gt0; rewrite /diam.
have [x ->] := eq_bigmax (fun x => \max_(y : G) dist x y) G_gt0.
by have [y ->] := eq_bigmax (dist x) G_gt0; exists x, y.
Qed.

Lemma diam_lt_card : 0 < #|G| -> connected [set: G] -> diam < #|G|.
Proof.
move=> /eq_diam [x [y ->]] /connectedTE conn_G.
by rewrite dist_lt_card conn_G.
Qed.

End Distance.
