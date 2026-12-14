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
from [x] ([euler_trail_reach]).

Conversely, a multigraph has an Euler circuit from [x] iff every
vertex has even degree and every edge can be reached from [x]
([euler_circuitP]). The proof follows Hierholzer: a trail can be
extended as long as its end has an unused edge ([extend_trail]); once
it is closed, a closed trail through an unused edge at one of its
vertices is inserted into it ([euler_trail_ext]).

If [x != y], there is an Euler trail from [x] to [y] iff [x] and [y]
are the only vertices of odd degree and every edge can be reached
from [x] ([euler_trailP]). Hence a multigraph whose edges can all be
reached from one vertex and with at most two vertices of odd degree
has an Euler trail ([euler_trail_card]). *)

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

Lemma uwalk_rev x y w : uwalk x y w -> uwalk y x (rev w).
Proof.
elim: w x => [x /eqP->|e w IH x /existsP[b /andP[/eqP<- wW]]].
  exact: eqxx.
rewrite rev_cons -cats1 (uwalk_cat (IH _ wW)) //.
by have := uwalk1 (~~ b) e; rewrite negbK.
Qed.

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

(** ** Hierholzer's construction *)

Lemma uwalk_cross (S : pred G) x y w : uwalk x y w -> x \in S -> y \notin S ->
  exists e b, [/\ e \in w, endpoint b e \in S & endpoint (~~ b) e \notin S].
Proof.
elim: w x => [x /eqP-> ->//|e w IH x /= /existsP[b /andP[/eqP<- wW]] eS yS].
case: (boolP (endpoint (~~ b) e \in S)) => [/IH|eNS].
  by case/(_ wW yS) => f [b' [fw fS fNS]]; exists f, b'; rewrite inE fw orbT.
by exists e, b; rewrite inE eqxx.
Qed.

Lemma sum_ends_uniq (P : pred (edge G)) w z : uniq w -> {subset w <= P} ->
  \sum_(e | P e) ends_at z e =
  \sum_(e <- w) ends_at z e + \sum_(e | P e && (e \notin w)) ends_at z e.
Proof.
move=> wU wP; rewrite (bigID (mem w)) /= big_uniq //; congr (_ + _).
by apply: eq_bigl => e; rewrite andb_idl // => /wP.
Qed.

(** A trail in [F] from [x] to [y] extends to a trail in [F] from [x] to
[t] if the parity condition on the unused edges of [F] holds. *)
Lemma extend_trail (F : {set edge G}) x y t w :
  uwalk x y w -> uniq w -> {subset w <= F} ->
  (forall z, odd (\sum_(e in F | e \notin w) ends_at z e) =
             (y == z) (+) (t == z)) ->
  exists w', [/\ uwalk x t (w ++ w'), uniq (w ++ w') & {subset w ++ w' <= F}].
Proof.
elim/(size_ind (fun w => #|F| - size w)) : w y => w IH y wW wU wF wP.
have [<-|yNt] := eqVneq y t; first by exists [::]; rewrite cats0.
have [e /andP[eF eNw] /existsP[b /eqP eby]] :
    exists2 e, (e \in F) && (e \notin w) & incident y e.
  apply/exists_inP; move: (wP y); rewrite eqxx eq_sym (negbTE yNt).
  apply: contraLR => /exists_inPn eN; rewrite big1 // => e /eN.
  by rewrite -ends_at_gt0 lt0n negbK => /eqP.
have ltw : #|F| - size (w ++ [:: e]) < #|F| - size w.
  rewrite size_cat addn1 subnS ltn_predL subn_gt0 -ltnS.
  rewrite -[(size w).+1]/(size (e :: w)) -(card_uniqP _) /= ?eNw //.
  by apply/subset_leq_card/subsetP => f; rewrite inE => /predU1P[->|/wF].
have eW : uwalk x (endpoint (~~ b) e) (w ++ [:: e]).
  by rewrite (uwalk_cat wW) // -eby uwalk1.
have eU : uniq (w ++ [:: e]) by rewrite cats1 rcons_uniq eNw.
have eF' : {subset w ++ [:: e] <= F}.
  by move=> f; rewrite mem_cat mem_seq1 => /orP[/wF|/eqP->].
have eP z : odd (\sum_(f in F | f \notin w ++ [:: e]) ends_at z f) =
            (endpoint (~~ b) e == z) (+) (t == z).
  move: (wP z); rewrite (bigD1 e) /= ?eF ?eNw // oddD (ends_atE b) eby.
  rewrite oddD !oddb -addbA => /addbI <-; rewrite addKb; congr odd.
  by apply: eq_bigl => f; rewrite mem_cat mem_seq1 negb_or andbA.
have [w' [W U S]] := IH _ ltw _ eW eU eF' eP.
by exists (e :: w'); rewrite -cat1s catA.
Qed.

(** A trail from [x] to [y] whose unused edges give even degrees extends
to an Euler trail if every edge can be reached from [x]. *)
Lemma euler_trail_ext x y w :
  (forall e, exists p, uwalk x (source e) p) ->
  uwalk x y w -> uniq w ->
  (forall z, ~~ odd (\sum_(e | e \notin w) ends_at z e)) ->
  exists w', euler_trail x y w'.
Proof.
move=> reach.
elim/(size_ind (fun w => #|edge G| - size w)) : w => w IH wW wU wP.
case: (pickP [pred f | f \notin w]) => [f /= fNw|wT]; last first.
  exists w; rewrite /euler_trail wW uniq_perm ?enum_uniq // => e.
  by rewrite mem_enum; move/negbFE: (wT e).
pose S := [pred z | (x == z) || has (incident z) w].
have [g [b [gNw gS]]] : exists g b, g \notin w /\ endpoint b g \in S.
  have [fS|fNS] := boolP (source f \in S); first by exists f, false.
  have [p pW] := reach f.
  have xS : x \in S by rewrite inE eqxx.
  have [g [b [_ gS gNS]]] := uwalk_cross pW xS fNS.
  exists g, b; split => //; apply: contra gNS => gw; rewrite inE.
  by apply/orP; right; apply/hasP; exists g => //; apply/existsP; exists (~~ b).
have [w1 [w2 [def_w W1 W2]]] := uwalk_split wW gS.
have gF : {subset [:: g] <= [set e | e \notin w]}.
  by move=> e; rewrite mem_seq1 inE => /eqP->.
have gP z : odd (\sum_(e in [set e | e \notin w] | e \notin [:: g]) ends_at z e)
    = (endpoint (~~ b) g == z) (+) (endpoint b g == z).
  move: (wP z); rewrite (bigD1 g) //= oddD (ends_atE b) oddD !oddb.
  rewrite negb_add => /eqP; rewrite addbC => ->; congr odd.
  by apply: eq_bigl => e; rewrite inE mem_seq1.
have [c [cW cU cF]] := extend_trail (uwalk1 b g) (isT : uniq [:: g]) gF gP.
have pw : perm_eq (w1 ++ (g :: c) ++ w2) ((g :: c) ++ w).
  by rewrite def_w perm_catCA.
have cw : ~~ has (mem (g :: c)) w.
  by apply/hasPn => e ew; apply: contraL ew => /cF; rewrite inE.
have U : uniq (w1 ++ (g :: c) ++ w2) by rewrite (perm_uniq pw) cat_uniq cU cw.
have ltw : size w < size (w1 ++ (g :: c) ++ w2).
  by rewrite (perm_size pw) size_cat /= addSn ltnS leq_addl.
have leT : size (w1 ++ (g :: c) ++ w2) <= #|edge G|.
  by rewrite -(card_uniqP U) max_card.
apply: IH (uwalk_cat W1 (uwalk_cat cW W2)) U _.
  by rewrite ltn_sub2l // (leq_trans ltw).
have cF' : {subset g :: c <= [pred e | e \notin w]}.
  by move=> e /cF; rewrite inE.
move=> z; move: (wP z); rewrite (sum_ends_uniq z cU cF') oddD (uwalk_odd z cW).
rewrite addbb /= (eq_bigl (fun e => e \notin w1 ++ g :: c ++ w2)) // => e.
by rewrite def_w !(mem_cat, inE) -negb_or -!orbA orbCA (orbC (e \in w2)) -!orbA.
Qed.


(** ** Euler's theorem *)

Theorem euler_circuitP x :
  (exists w, euler_circuit x w) <->
  (forall z, ~~ odd (mdeg z)) /\ (forall e, exists p, uwalk x (source e) p).
Proof.
split=> [[w wE]|[even reach]].
  split=> [z|e]; first by rewrite (euler_trail_odd z wE) addbb.
  exact: euler_trail_reach wE.
apply: (@euler_trail_ext _ _ [::] reach (eqxx x) isT) => z.
by rewrite (eq_bigl xpredT) //; apply: even.
Qed.

Theorem euler_trailP x y : x != y ->
  (exists w, euler_trail x y w) <->
  (forall z, odd (mdeg z) = (z == x) || (z == y)) /\
  (forall e, exists p, uwalk x (source e) p).
Proof.
move=> xNy.
have xyE z : (x == z) (+) (y == z) = (z == x) || (z == y).
  rewrite !(eq_sym z); have [<-|//] := eqVneq x z.
  by rewrite eq_sym (negbTE xNy).
split=> [[w wE]|[odd_xy reach]].
  split=> [z|e]; first by rewrite (euler_trail_odd z wE) xyE.
  exact: euler_trail_reach wE.
have sub0 : {subset [::] <= [set: edge G]} by [].
have P0 z : odd (\sum_(e in [set: edge G] | e \notin [::]) ends_at z e) =
            (x == z) (+) (y == z).
  by rewrite xyE -odd_xy (eq_bigl xpredT) // => e; rewrite inE.
have [w [wW wU _]] :=
  @extend_trail [set: edge G] x x y [::] (eqxx x) isT sub0 P0.
apply: (euler_trail_ext reach wW wU) => z.
have wT : {subset w <= xpredT} by [].
have := odd_xy z; rewrite -xyE -(uwalk_odd z wW) /mdeg (sum_ends_uniq z wU wT).
by rewrite oddD -[X in _ = X]addbF => /addbI/negbT.
Qed.

(** Every edge can be reached from [x] and at most two vertices have odd
degree (so none or two, by [even_card_odd_mdeg]). *)
Corollary euler_trail_card x :
  (forall e, exists p, uwalk x (source e) p) ->
  #|[set z | odd (mdeg z)]| <= 2 -> exists y z w, euler_trail y z w.
Proof.
move=> reach; have := even_card_odd_mdeg; set A := [set z | _].
have [/cards0_eq A0 _ _|A0 oddA le2] := eqVneq #|A| 0.
  have even z : ~~ odd (mdeg z) by move/setP: A0 => /(_ z); rewrite !inE => ->.
  by have [w wE] := (euler_circuitP x).2 (conj even reach); exists x, x, w.
have /cards2P[u [v [uNv defA]]] : #|A| == 2.
  by move: A0 oddA le2; case: #|A| => [|[|[|]]].
have oddE z : odd (mdeg z) = (z == u) || (z == v).
  by move/setP: defA => /(_ z); rewrite !inE.
have [e /existsP[b /eqP ebu]] : exists e, incident u e.
  have := oddE u; rewrite eqxx => oddu; apply/existsP; apply: contraLR oddu.
  move=> /existsPn eN; rewrite /mdeg big1 // => e _.
  by move: (eN e); rewrite -ends_at_gt0 lt0n negbK => /eqP.
have [q qW] : exists q, uwalk x u q.
  have [p pW] := reach e; case: b ebu => <-; last by exists p.
  by exists (p ++ [:: e]); apply: uwalk_cat pW (uwalk1 false e).
have reach_u f : exists p, uwalk u (source f) p.
  have [p pW] := reach f.
  by exists (rev q ++ p); apply: uwalk_cat (uwalk_rev qW) pW.
have [w wE] := (euler_trailP uNv).2 (conj oddE reach_u).
by exists u, v, w.
Qed.

End Euler.
