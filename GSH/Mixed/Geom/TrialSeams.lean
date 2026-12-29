module

public import GSH.Mixed.Geom.TrialGuards

@[expose] public section

/-! Recover the actual raw geometry for every literal
concatenation of independently selected trial names. The
two incidence witnesses can refer to unrelated words. -/
set_option autoImplicit false
namespace GSH.Mixed.Trial
open GSH.Avoider GSH.Pay
open scoped Classical
noncomputable section

variable {α V I : Type} {g : RawScale} {R : Raw α g}
    {w u z t : Word α} {p q h v : Nat} {a : Region}
    {i : V ⊕ I} {l r : I}

open Geom
variable {K : Control R} {P : Pins K} {J : Book α V I}
  {L H : Cut α} {B Q X : Group α} {d b c n : Nat}


structure WestLow (K : Control R) (w : Word α) (c : Nat) (B X : Group α) : Prop where
  west : Group.West K w X c
  stem : Stem B.run X.run
  same : X.x=B.x

structure EastLow (K : Control R) (w : Word α) (b c : Nat) (Q X : Group α) : Prop where
  east : Group.East K w X c
  rim : Rim b c Q.run X.run
  same : X.y=Q.y

theorem Division.sent (yes : Division K L B) (z w : Word α) :
    ∃ X, WestLow K (L.join z w) L.a B X ∧ X.last R=L.a := by
  obtain ⟨X,h,s,t,f⟩ := yes.left.forward (L.western R z w)
  exact ⟨X,⟨h,s,t⟩,f⟩

theorem Division.received (yes : Division K H Q) (e : East R H w)
    (same : Slide R u (H.apply w) c H.b) :
    ∃ X, EastLow K u H.b c Q X ∧ X.first R=c := by
  obtain ⟨X,h,s,t,f⟩ := (yes.applied e).shift same.symm
  exact ⟨X,⟨h,s,t⟩,f⟩

inductive Seam (P : Pins K) (L H : Cut α) (u : Word α) (c : Nat) : Prop where
  | hh : Band P L → Band P H → WestBand P u L.a → EastBand P u c →
      HighMeeting K u (L.a-reach g) L.a c (c+reach g) → Seam P L H u c
  | lh {B X : Group α} : Division K L B → Band P H → WestLow K u L.a B X →
      EastBand P u c → Group.ToHigh K u X c → Seam P L H u c
  | hl {Q Y : Group α} : Band P L → Division K H Q → WestBand P u L.a →
      EastLow K u H.b c Q Y → Group.ToLow K u L.a Y → Seam P L H u c
  | ll {B Q X Y : Group α} : Division K L B → Division K H Q →
      WestLow K u L.a B X → EastLow K u H.b c Q Y →
      (X=Y ∨ Group.Between K u X Y) → Seam P L H u c

theorem seam (left : Valid P L) (right : Valid P H) (e : East R H w)
    (pad : Iter R.pad z) : Seam P L H (L.join z w) (L.resume z) := by
  have text := L.pads z w pad
  have order := L.sequence z
  have slide := L.given z w H P.covariant
  rcases left with west|⟨B,west⟩
  · have l := west.sent z w
    rcases right with east|⟨Q,east⟩
    · have r := east.received e slide
      exact .hh west east l r (meet l r order text)
    obtain ⟨Y,h,f⟩ := east.received e slide
    obtain ⟨Z,g,s,d,t⟩ := h.east.attach P.covariant f order text
    exact .hl west east l ⟨g,by rw [s];exact h.rim,d.trans h.same⟩ t
  obtain ⟨X,h,f⟩ := west.sent z w
  rcases right with east|⟨Q,east⟩
  · have r := east.received e slide
    obtain ⟨U,g,s,d,t⟩ := h.west.attach P.covariant f order slide.first text
    exact .lh west east ⟨g,by rw [s];exact h.stem,d.trans h.same⟩ r t
  obtain ⟨Y,j,k⟩ := east.received e slide
  obtain ⟨U,Z,g,l,s,d,x,y,t⟩ := Group.contact h.west j.east P.covariant f k order text
  exact .ll west east ⟨g,by rw [s];exact h.stem,x.trans h.same⟩
    ⟨l,by rw [d];exact j.rim,y.trans j.same⟩ t

theorem Linked.seam (link : Linked R J i l r z w) (book : ∀ n, Valid P (J.cut n)) :
    Seam P (J.cut l) (J.cut r) ((J.cut l).join z w) ((J.cut l).resume z) :=
  Trial.seam (book l) (book r) link.view link.pads

end
end GSH.Mixed.Trial
