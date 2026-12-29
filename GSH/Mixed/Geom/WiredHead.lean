module

public import GSH.Mixed.Geom.LabelSupplied

@[expose] public section

/-! A cursor beginning after an arbitrary prior and before a fixed
cut on the wire. The new history reads the same first episode
of the wire and leaves the same remaining assignments unread. -/
set_option autoImplicit false
namespace GSH.Joining
open Mixed Mixed.Cold
open GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}

variable {x y i' j' z' : Nat}

variable {P : Type} {t₀ u₀ v₀ w₀ l₀ r₀ z₀ : Wire α M D P g.d}


/-- First visible episode after loading the indicated history. -/
def openedTape (l : Geom.Tape α M D g.d) (w₀ : Wire α M D P g.d) :=
  l++Wire.bare (cutSeal w₀).1

structure Earlier (L : Nat) (t₀ v₀ : Wire α M D P g.d) (l : Geom.Tape α M D g.d)
    (i j : Nat) : Prop where
  placed : ∃ l₀, t₀=l₀++v₀ ∧ WellFormed L l₀ ∧ headAt l₀≤i ∧
    i+headAt l=j+headAt l₀
  history : History L l
  valid : WellFormed L v₀

namespace Earlier
variable (h : Earlier L t₀ v₀ l i j)
include h

theorem revise : Revises L (Wire.bare t₀) (openedTape l v₀) i j := by
  obtain ⟨p,rfl,wf,lo,pos⟩ := h.placed
  have eq : headAt (Wire.bare p)=headAt p := by simp [headAt]
  exact ⟨Wire.bare p,l,Wire.bare v₀,Wire.bare_append ..,by rw [Wire.cut];rfl,
    wf.map _,h.history,h.valid.map _,by omega,by omega⟩

theorem segment : Segment L (openedTape l v₀) := h.revise.segment

theorem cut (text : t₀=r₀++w₀) (wf : WellFormed L r₀) (pos : 0<k)
    (eq : headAt r₀=i+k) :
    ∃ p, v₀=p++w₀ ∧ WellFormed L p ∧ headAt l+headAt p=j+k := by
  obtain ⟨a,rfl,ok,lo,read⟩ := h.placed
  rcases List.append_eq_append_iff.mp text with ⟨p,rfl,e⟩|⟨p,rfl,_⟩
  · rw [head_advance] at eq
    exact ⟨p,e,drop_prior ok wf,by omega⟩
  rw [head_advance] at lo
  omega

end Earlier
end
end GSH.Joining
