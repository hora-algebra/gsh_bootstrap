module

public import GSH.Mixed.Geom.Joined

@[expose] public section

/-! To bound the price of a span after replacing an arbitrary
initial history and truncating the end, compare work at the
genuine sites before clipping. A hidden early seal in the original
history is harmless. -/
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


def Carries (F : Almanac T R s C L D) (t u : Geom.Tape α M D g.d) (x y : Nat) :=
  ∀ i, 2*s.δ≤i → y+i<F.stop u → (F.line u).site (y+i) →
    x+i<F.stop t ∧ (F.line t).site (x+i)

theorem recut (fin : F.Final) (h : WellFormed L (l++(w++v)))
    (p : WellFormed L (r++(w++v))) (d : WellFormed L (r++w)) :
    Carries F (l++(w++v)) (r++w) (headAt l) (headAt r) := by
  intro i lo live hit
  have b := F.within _ d
  have l₁ : headAt r+i≤headAt (r++w) := by omega
  have l₂ : headAt l+i≤headAt (l++(w++v)) := by
    rw [head_advance] at l₁
    rw [head_advance,head_advance]
    omega
  have seen : SamePast (r++w) (r++(w++v)) (headAt r+i) :=
    ⟨r++w,[],v,(List.append_nil _).symm,(List.append_assoc ..).symm,l₁⟩
  have old := F.same_site d p seen hit
  have same : Together (r++(w++v)) (l++(w++v)) (headAt r) (headAt l) 0 :=
    ⟨r,l,w++v,rfl,rfl,rfl,rfl⟩
  have eq := shared_suffix (A:=F.extended _ p) (X:=F.extended _ h) same (Nat.zero_le _)
    (by change headAt r≤headAt (r++(w++v))+1;rw [head_advance];omega)
    (by change headAt l≤headAt (l++(w++v))+1;omega)
    (by change headAt (r++(w++v))+1+headAt l=headAt (l++(w++v))+1+headAt r
        simp only [head_advance];omega)
  have actual : (F.line (l++(w++v))).site (headAt l+i) :=
    eq.bits (i:=i) (by have := F.space.large;omega) old
  exact ⟨fin.available h l₂ actual,actual⟩

namespace Carries
variable (h : Carries F t u x y)
include h

theorem rate (lo : 2*s.δ≤i) :
    (F.line u).tick s.δ (y+i) ≤ (F.line t).tick s.δ (x+i) := by
  have e : IsFirst (F.line u).site (F.line u).bound (y+i) ((F.line u).pick (y+i)) :=
    search _ _ _
  by_cases live : (F.line u).pick (y+i)<(F.line u).bound ∧ (F.line u).pick (y+i)≤y+i+40*s.δ
  · let q := (F.line u).pick (y+i)-y
    have := e.lower
    have b := live.1
    have c := live.2
    have later : i≤q := by unfold q;omega
    have same : y+q=(F.line u).pick (y+i) := by unfold q;omega
    obtain ⟨existsOn,hit⟩ := h q (by omega) (by rw [same];exact b)
      (by rw [same];exact e.yes b)
    rw [(F.line t).tick_one s.δ (y:=x+q) (by omega) existsOn hit (by omega)]
    exact (F.line u).unit _ _
  rw [Line.tick,ite_eq_right live];omega

end Carries

end
end GSH.Joining
