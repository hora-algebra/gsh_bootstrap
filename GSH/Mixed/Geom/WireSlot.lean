module

public import GSH.Mixed.Geom.WireAnchor

@[expose] public section

/-! An episode opening immediately after the output of a physical
contact, with the new history unrestricted apart from its syntax.
The hidden output may follow the receiving cut by an unbounded
number of displayed letters. -/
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

variable {f₀ : Frame α M (D × P) g.d}

theorem frame_anchor (F : Almanac T R s C L D)
    (wf : WellFormed L t₀) (eq : t₀=l₀++f₀.emit++v₀)
    (ok : f₀.Admissible L) (history : History L l) (early : headAt l₀≤i+s.δ) :
    Anchor F t₀ v₀ l i (endAt l₀ f₀) := by
  obtain ⟨p⟩ := (finish_here (f:=f₀) eq).display wf
  have e : l₀++f₀.emit=p.pre++p.frame.emit := List.append_cancel_right (eq.symm.trans p.eq)
  have length : headAt (l₀++f₀.emit)=endAt l₀ f₀ := by simp [headAt,endAt]
  have pre : WellFormed L (l₀++f₀.emit) := by
    rw [e]
    exact p.prefix_ok.append (WellFormed.emit p.valid)
  refine ⟨⟨_,eq,pre,length⟩,history,p.suffix_ok,?_⟩
  have text : Wire.bare t₀=Wire.bare l₀++(f₀.mapPayload Prod.fst).emit++Wire.bare v₀ := by
    rw [eq,Wire.bare_append,Wire.bare_append]
    exact congrArg (fun z => Wire.bare l₀++z++Wire.bare v₀) (f₀.map_emit Prod.fst)
  have bound := tokenPrice F (wf.map Prod.fst) text (ok.map Prod.fst)
  have start : headAt l₀=headAt (Wire.bare l₀) := by simp [headAt]
  have after : headAt (Wire.bare l₀++(f₀.mapPayload Prod.fst).emit)=endAt l₀ f₀ := by
    rw [←Frame.map_emit]
    change headAt (Wire.bare l₀++Wire.bare f₀.emit)=_
    rw [←Wire.bare_append,←length];simp [headAt]
  change (F.line (Wire.bare t₀)).clock s.δ _ ≤
    (F.line (Wire.bare t₀)).clock s.δ _ + _ at bound
  rw [after,←start] at bound
  have := (F.line (Wire.bare t₀)).ordered s.δ early
  have := (F.line (Wire.bare t₀)).at_most s.δ (Nat.le_add_right i s.δ)
  omega

end
end GSH.Joining
