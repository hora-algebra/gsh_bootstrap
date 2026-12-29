module

public import GSH.Mixed.Geom.Centers

@[expose] public section

/-! Exact location of the center and compulsory post of a
designated output in terms of its available suffix. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open GSH.Avoider
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {t r : Tape α M D g.d}
  {x b b' c z : Nat} {k : Kind} {j : Fin (3*g.d+1)} {y : D}
  {p i n m : Nat}

def locate {d : Nat} (x : Nat) (j : Fin (3*d+1)) (r : Tape α M D d) :=
  x + min j.val (delay r)

namespace Finished
variable (f : Finished t x k j y r) (active : k ≠ .passive)
  (ok : WellFormed L t) (size : Wide s g.d L)
include f active ok size

theorem located (T : Action α M V) (R : Raw α g) (wide : 100*s.R ≤ n) (inside : n<L) :
    ∃ b, x ≤ b ∧ b ≤ x+10*g.d ∧ broken T R s t b ∧
      GSH.Sites.Low s (observed T R t) (x-n) b ∧ adjust T R s t b = locate x j r := by
  obtain ⟨b,l,u,en,here,low⟩ :=
    (f.active active).here ok T R.letter size.align wide inside
  let A : Port t b := ⟨x,k,j,y,r,f,active,l,u⟩
  exact ⟨b,l,u,⟨en,here⟩,low,A.adjust_eq ok size.facts.2.2.2.1 T R s⟩

theorem member_center (T : Action α M V) (R : Raw α g) :
    center T R s t (locate x j r) := by
  obtain ⟨b,_,_,h,_,e⟩ := f.located active ok size T R (Nat.le_refl _)
    (by have := size.facts; omega)
  exact ⟨b,h,e⟩

theorem first_break (T : Action α M V) (R : Raw α g)
    (wide : 100*s.R ≤ n) (inside : n<L) :
    let b := br T R s t (locate x j r)
    x ≤ b ∧ b ≤ x+10*g.d ∧ GSH.Sites.Low s (observed T R t) (x-n) b := by
  obtain ⟨b,l,r,h,low,e⟩ := f.located active ok size T R wide inside
  dsimp only
  rw [←e,h.br_eq size]
  exact ⟨l,r,low⟩

theorem forced_iff (T : Action α M V) (R : Raw α g) :
    compulsory T R s t (locate x j r) ↔ k.right ∧ k.hard=false := by
  obtain ⟨b,l,u,h,_,e⟩ := f.located active ok size T R (Nat.le_refl _)
    (by have := size.facts; omega)
  let A : Port t b := ⟨x,k,j,y,r,f,active,l,u⟩
  constructor
  · rintro ⟨b',h',e',B,yes⟩
    have same : b'=b := by
      have := h.br_eq size
      have := h'.br_eq size
      rw [e'] at this
      rw [←e,h.br_eq size] at this
      exact this.symm
    subst b'
    rw [B.unique A ok size.facts.2.2.2.1] at yes
    exact yes
  · intro yes
    exact ⟨b,h,e,A,yes⟩

end Finished

theorem compulsory.exact (h : compulsory T R s t c) (ok : WellFormed L t) (size : Wide s g.d L) :
    ∃ x k j y r, Finished t (x:Nat) k j y r ∧ k.right ∧ k.hard=false ∧ c=locate x j r := by
  obtain ⟨b,_,rfl,A,force⟩ := h
  exact ⟨A.x,A.k,A.j,A.data,A.rest,A.read,force.1,force.2,A.adjust_eq ok size.facts.2.2.2.1 T R s⟩

end
end GSH.Mixed.Geom.Tape
