module

public import GSH.Mixed.Voices
public import GSH.Mixed.Geom.SmoothSite
public import GSH.Mixed.Geom.SmoothPrompt

@[expose] public section

/-!
The angular issuance in the signed table, including the
unusable branch when the next visit has too little width.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

variable {T : Action α M V} {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D} {q i j k r : Nat}
    {t u : Tape α M D g.d} {w v : Journal α M D g.d}

open GSH.Dispatch GSH.Mixed.PacketSpec

variable {H E : Type} {p : Param} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {B : Board K H D g.d}

namespace SmoothSite
variable (h : SmoothSite F r w v q)
include h

theorem completed (after : r≤i) (a : Attend (F.changed w) i)
    (done : block (F.changed w) i<block (F.changed w) q)
    (room : i+S.widthAt≤(F.line (Journal.erase w)).next i) :
    F.SmoothCommon S (Journal.erase w) (Journal.erase v) i := by
  have hi := h.follow after a done
  exact ⟨⟨h.first,a.alive,room,Nat.lt_of_le_of_lt hi h.here.1,rfl⟩,
    h.second,h.same.shorter hi,Nat.lt_of_le_of_lt hi h.later⟩

theorem issued (prompt : F.SmoothPrompt S B) (after : r≤i) (a : Attend (F.changed w) i)
    (done : block (F.changed w) i<block (F.changed w) q) :
    F.steady S B (Journal.erase w) i=F.steady S B (Journal.erase v) i ∧
    F.anchor S B (Journal.erase w) i=F.anchor S B (Journal.erase v) i := by
  by_cases room : i+S.widthAt≤(F.line (Journal.erase w)).next i
  · have k := h.completed after a done room
    exact ⟨k.same_steady prompt,k.same_anchor prompt⟩
  have no₁ : ¬ F.highOK S (Journal.erase w) i := fun e => room e.2.2.1
  rw [h.follows after a done] at room
  have no₂ : ¬ F.highOK S (Journal.erase v) i := fun e => room e.2.2.1
  simp only [Almanac.steady,Almanac.highData,Almanac.anchor,Almanac.okHigh,
    no₁,no₂,false_and,ite_false,and_self]

end SmoothSite

end
end GSH.Mixed.Cold
