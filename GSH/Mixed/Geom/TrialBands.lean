module

public import GSH.Mixed.Geom.ReviewBridge
public import GSH.Mixed.Geom.RightShield

@[expose] public section

/-! Placement requirements for the two sorts of genuine
trial cuts. All widths are measured in raw letters. -/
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


theorem East.before (e : East R H w) :
    Fragment R H.word (H.apply w) 0 H.front := by
  rcases e with eq|⟨j,wide,_,seen⟩
  · rw [eq]
    exact ⟨H.high,H.high,fun _ _ _ => rfl⟩
  exact seen.smaller (Nat.le_refl _) wide

theorem East.present (e : East R H w) (yes : B.run.Yes R H.word n)
    (ready : min H.word.length (B.run.hi+1)≤H.front) :
    B.run.Yes R (H.apply w) n := by
  rcases e with eq|⟨j,wide,late,seen⟩
  · rwa [eq]
  exact seen.yes yes (.inl rfl) (by omega)

structure Division (K : Control R) (H : Cut α) (B : Group α) : Prop where
  hand : H.side=.low
  left : Group.West K H.word B H.a
  right : Group.East K H.word B H.b
  demand : min H.word.length (B.run.hi+g.base)≤H.front

structure Band (P : Pins K) (H : Cut α) : Prop where
  hand : H.side=.high
  none : H.a=H.b
  left : LitLeft P H.word H.a
  right : RightTest P H.word H.b
  quiet : SignedRight K H.word H.b
  back : g.G≤H.a
  ahead : H.b+g.G≤H.front
  behind : Bare R H.word (H.a-g.G) H.a (4000*g.base)
  past : Bare R H.word H.b (H.b+g.G) (4000*g.base)

def Valid (P : Pins K) (H : Cut α) := Band P H ∨ ∃ B, Division K H B

theorem Division.applied (yes : Division K H B) (e : East R H w) :
    Group.East K (H.apply w) B H.b := by
  have := g.thick
  exact ⟨⟨e.present yes.right.good.1 (by have := yes.demand;omega),yes.right.good.2⟩,
    yes.right.place,yes.right.span⟩

structure WestBand (P : Pins K) (w : Word α) (c : Nat) : Prop where
  left : LeftTest P w c
  back : g.G≤c
  guard : Bare R w (c-g.G) c (4000*g.base)

structure EastBand (P : Pins K) (w : Word α) (c : Nat) : Prop where
  right : RightTest P w c
  quiet : SignedRight K w c
  ahead : c+g.G≤w.length
  guard : Bare R w c (c+g.G) (4000*g.base)

theorem Band.sent (yes : Band P L) (z w : Word α) :
    WestBand P (L.join z w) L.a := by
  have left := L.western R z w
  refine ⟨left.tested yes.left,yes.back,?_⟩
  have e : L.a-g.G+g.G=L.a := Nat.sub_add_cancel yes.back
  have guard := yes.behind
  have use := left.review (a:=L.a-g.G) (n:=g.G) (Nat.zero_le _) (Nat.le_of_eq e)
  have h := use.guard P.covariant (e:=4000*g.base) (by rwa [e])
  rwa [e] at h

theorem Band.received (yes : Band P H) (e : East R H w)
    (same : Slide R u (H.apply w) c H.b) :
    EastBand P u c := by
  have read := e.before.review (Nat.zero_le _) yes.ahead
  have span := read.join (same.symm.review read.later)
  have space : 1502*g.base*g.d≤g.G :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) g.room
  exact ⟨span.right space yes.right,span.quiet space yes.right yes.quiet,
    span.later,span.guard P.covariant yes.past⟩

end
end GSH.Mixed.Trial
