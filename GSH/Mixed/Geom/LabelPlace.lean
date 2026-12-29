module

public import GSH.Mixed.Geom.LabelEnd

@[expose] public section

/-! Actual center coordinates and their compulsory flags are
invariant when the auxiliary assignment is forgotten. -/
set_option autoImplicit false
namespace GSH.Joining.Labels
open Mixed Mixed.Cold
open GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}

variable {x y i' j' z' : Nat}

variable {D' : Type} {h : D → D'} {t' u' : Geom.Tape α M D' g.d}


theorem adjust_eq (T : Action α M V) (R : Raw α g) (h : D → D')
    (space : Wide s g.d L) (wf : WellFormed L t) (b : Nat) :
    adjust T R s (mapPayload h t) b=adjust T R s t b := by
  by_cases live : Nonempty (Port t b)
  · obtain ⟨p⟩ := live
    obtain ⟨r,eq,_⟩ := port h p
    rw [r.adjust_eq (wf.map h) space.facts.2.2.2.1,p.adjust_eq wf space.facts.2.2.2.1,eq]
  have empty : ¬ Nonempty (Port (mapPayload h t) b) :=
    fun ⟨p⟩ => live ⟨(prior p).choose⟩
  rw [adjust,dite_eq_right empty,adjust,dite_eq_right live,sight]

theorem center_eq (T : Action α M V) (R : Raw α g) (h : D → D')
    (space : Wide s g.d L) (wf : WellFormed L t) :
    center T R s (mapPayload h t)=center T R s t := by
  funext c
  simp only [center,broken,sight,mapPayload_letters,adjust_eq T R h space wf]

theorem forced (h : D → D') (t : Geom.Tape α M D g.d) (b : Nat) :
    (∃ U : Port (mapPayload h t) b, U.forced) ↔ ∃ U : Port t b, U.forced := by
  constructor
  · rintro ⟨p,z⟩
    obtain ⟨r,_,eq⟩ := prior p
    exact ⟨r,eq.mpr z⟩
  rintro ⟨p,z⟩
  obtain ⟨r,_,eq⟩ := port h p
  exact ⟨r,eq.mpr z⟩

theorem compulsory_eq (T : Action α M V) (R : Raw α g) (h : D → D')
    (space : Wide s g.d L) (wf : WellFormed L t) :
    compulsory T R s (mapPayload h t)=compulsory T R s t := by
  funext c
  simp only [compulsory,broken,sight,mapPayload_letters,adjust_eq T R h space wf,forced]

end
end GSH.Joining.Labels
