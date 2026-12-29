module

public import GSH.Mixed.Geom.Fragment

@[expose] public section

/-! Both preview tests can be performed entirely in their
advertised windows. The second uses only a bounded beginning
of the next support, including the case of an unseen end. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k h : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}

namespace Control
variable (K : Control R)

def look := 45*K.C*g.d+20*g.d

theorem look_size : 20*g.d≤K.look ∧ K.look+100*g.d≤g.base := by
  have := g.positive
  have := K.wide
  have := K.setup
  have := K.late
  have h := Nat.le_mul_of_pos_right K.C g.positive
  rw [Nat.mul_assoc] at *
  unfold look
  rw [Nat.mul_assoc]
  omega

end Control

namespace Fragment
variable (u : Fragment R w w' a b)
include u

theorem preview (span : F.lo+4*g.d≤F.stop R) (lo : a+4*g.d≤F.stop R)
    (room : F.stop R+20*g.d≤b) (seen : F.Sees R w G) :
    ∃ H : Run α, F.Sees R w' H ∧ H.start R=G.start R ∧ H.q=G.q ∧ H.f=G.f ∧
      min G.hi b≤H.hi := by
  have := g.positive
  have := seen.2.1.small
  have := seen.2.2
  have := seen.2.1.offset
  obtain ⟨H,orig,per,phase,extends',actual⟩ :=
    u.forward seen.2.1 (Or.inr (by omega)) (by omega)
  have same : H.start R=G.start R := by simp [Run.start,per,orig,phase]
  have live : H.Yes R w' (10*g.d) := by
    by_cases short : G.hi<b
    · have real := u.yes seen.2.1 (Or.inr (by omega)) short
      have e : H=G := by
        have := real.extent (by omega)
        exact Run.Yes.unique (show H.Yes R w' 0 from ⟨actual,Nat.zero_le _⟩) real (by omega)
      exact e.symm ▸ real
    exact Run.support_size actual (by omega)
  have ne : F≠H := by intro e;subst H;omega
  exact ⟨H,⟨ne,live,by omega,by omega⟩,same,per,phase,extends'⟩

theorem near_target (span : F.lo+4*g.d≤F.stop R) (lo : a+4*g.d≤F.stop R)
    (room : F.stop R+20*g.d≤b) : F.target R w=F.target R w' := by
  cases left : F.preview R w with
  | some G =>
    obtain ⟨H,seen,same,_⟩ := u.preview span lo room (Run.preview_some.mp left)
    rw [seen.target_eq,same,(Run.preview_some.mp left).target_eq]
  | none =>
    cases right : F.preview R w' with
    | none => simp [Run.target,left,right]
    | some G =>
      obtain ⟨H,seen,_⟩ := u.symm.preview span lo room (Run.preview_some.mp right)
      rw [Run.preview_some.mpr seen] at left
      contradiction

theorem near_long (span : F.lo+4*g.d≤F.stop R) (lo : a+4*g.d≤F.stop R)
    (room : F.stop R+K.look≤b) (h : F.Long w K i) : F.Long w' K i := by
  obtain ⟨G,seen,many,hi,aligned⟩ := h
  have := K.look_size
  obtain ⟨H,real,same,per,phase,wide⟩ := u.preview span lo (by omega) seen
  have := seen.2.2
  have := g.positive
  have := seen.2.1.inner (by omega)
  have le := Nat.mul_le_mul_right G.q many
  have room' := Nat.mul_le_mul_left (45*K.C) seen.2.1.small
  unfold Control.look at room
  unfold Run.stop Run.pos at *
  have long : 45*K.C≤H.count R := by
    change _ ≤ (H.hi-H.start R)/H.q
    rw [Nat.le_div_iff_mul_le real.2.1.positive,per]
    omega
  refine ⟨H,real,long,hi,Run.indexed real.2.1.support ?_ ?_ ?_⟩
  · have := aligned.bounds
    have := real.2.1.offset
    unfold Run.pos
    omega
  · have x := Run.pos_mono (A:=F) (R:=R) hi
    have := aligned.bounds
    unfold Run.stop Run.pos at *
    omega
  · rw [per,phase]
    exact seen.2.1.aligned aligned

theorem target (support : F.Yes R w (2*K.pre)) (lo : a=0 ∨ a<F.lo)
    (room : F.stop R+20*g.d≤b) : F.target R w=F.target R w' := by
  have := K.wide
  have := support.span
  have := support.offset
  exact u.near_target (by omega) (by omega) room

theorem long (support : F.Yes R w (2*K.pre)) (lo : a≤F.lo)
    (room : F.stop R+K.look≤b) (h : F.Long w K i) : F.Long w' K i := by
  have := K.wide
  have := support.span
  have := support.offset
  exact u.near_long (by omega) (by omega) room h

end Fragment
end
end GSH.Mixed.Geom
