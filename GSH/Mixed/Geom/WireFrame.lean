module

public import GSH.Mixed.Geom.WireMeet

@[expose] public section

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


theorem wire_anchor (F : Almanac T R s C L D)
    (text : Wire.bare t₀=t)
    (wf : WellFormed L t)
    (active : ActiveFrame L t l f v)
    (hist : History L r)
    (early : headAt l≤i+s.δ) :
    ∃ v₀ : Wire α M D P g.d, Wire.bare v₀=v ∧ Anchor F t₀ v₀ r i (endAt l f) := by
  obtain ⟨p⟩ := (finish_here (f:=f) active.text).display wf
  have e : l++f.emit=p.pre++p.frame.emit := List.append_cancel_right (active.text.symm.trans p.eq)
  have full : WellFormed L (l++f.emit) := by rw [e];exact p.prefix_ok.append (WellFormed.emit p.valid)
  obtain ⟨pre,tail,id,tag,read⟩ := List.map_eq_append_iff.mp (text.trans active.text)
  change Wire.bare pre=l++f.emit at tag
  change Wire.bare tail=v at read
  have len : headAt (l++f.emit)=endAt l f := by simp [headAt,endAt]
  have size : headAt pre=endAt l f := by
    rw [←len,←tag];simp [headAt]
  refine ⟨tail,read,⟨pre,id,Labels.plain_syntax (h:=Prod.fst) (by change WellFormed L (Wire.bare pre);rw [tag];exact full),size⟩,
    hist,Labels.plain_syntax (h:=Prod.fst) (by change WellFormed L (Wire.bare tail);rw [read];exact p.suffix_ok),?_⟩
  rw [text]
  have cost := tokenPrice F wf active.text active.valid
  rw [len] at cost
  have := (F.line t).ordered s.δ early
  have := (F.line t).at_most s.δ (Nat.le_add_right i s.δ)
  omega

end
end GSH.Joining

