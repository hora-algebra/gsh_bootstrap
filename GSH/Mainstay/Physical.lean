module

public import GSH.Mainstay.Code

@[expose] public section

/-!
Actual low receivers at two cuts with identical suffixes
supply the required aligned tail of the raw run, whether
or not their two raw starts are visible from that tail.
-/
set_option autoImplicit false
namespace GSH.Fixture
open Mixed Mixed.Geom Avoider
variable {A M V D : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {a b i j d : Nat} {F G H : Run A} {u v : Word A} {p q : Geom.Prior}
    {T : Action A M V}

namespace AlignedTail
variable {H₁ H₂ : Geom.Group A}

theorem end_room (h : Geom.Group.East K u H₁ a) : a+4*g.d≤H₁.run.stop R := by
  have := h.good.right_length
  have := h.span
  have := h.place
  have := Nat.le_mul_of_pos_right H₁.y h.good.1.positive
  have := K.scales
  omega

theorem actual (shift : Slide R u v a b)
    (w₁ : Geom.Group.East K u H₁ a) (w₂ : Geom.Group.East K v H₂ b) :
    AlignedTail K u v a b H₁.run H₂.run := by
  have := w₁.good.bounds
  have := w₂.good.bounds
  have := w₁.place
  have := w₂.place
  have := w₂.future
  obtain ⟨X,pair,h,lo⟩ := shift.rim w₁.good.1 (by omega) (by omega)
  have e : X=H₂.run := by
    have := pair.right
    have := w₁.future
    exact h.unique w₂.good.1 (by omega)
  subst X
  exact ⟨shift,pair,w₁.good.1,w₂.good.1,by omega,lo,end_room w₁,end_room w₂⟩

end AlignedTail

abbrev Entrance (d : Nat) := Fin (3*d+1) × Bool

def entrance (F : Run A) (R : Raw A g) (p : Geom.Prior) : Entrance g.d :=
  (Geom.clamp (3*g.d) (F.entry R p),p.near (F.start R) g.d)


theorem Entrance.listed (d : Nat) : Listed (Entrance d) :=
  (Listed.fin _).prod PacketSpec.bools

theorem same_entrance (x : F.Ready K u p) (y : G.Ready K v q)
    (eq : entrance F R p=entrance G R q) :
    (F.plan K u p).i=(G.plan K v q).i ∧ (F.plan K u p).near=(G.plan K v q).near := by
  refine ⟨?_,congrArg Prod.snd eq⟩
  change F.entry R p=G.entry R q
  have i : F.entry R p≤3*g.d := x.good.trim.1
  have j : G.entry R q≤3*g.d := y.good.trim.1
  have f := congrArg (fun t => t.1.val) eq
  simpa only [entrance,Geom.clamp_ok i,Geom.clamp_ok j] using f

end GSH.Fixture

