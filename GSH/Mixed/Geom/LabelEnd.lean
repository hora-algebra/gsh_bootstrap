module

public import GSH.Mixed.Geom.LabelSight

@[expose] public section

/-! The exclusive upper bound depends on the last hard seal
but not on any of its payload fields. -/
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


theorem mapped (h : D → D') (a : Closes L t u f) :
    Closes L (mapPayload h t) (mapPayload h u) (f.mapPayload h) :=
  ⟨by rw [a.ending,mapPayload_append,Frame.map_emit],a.valid.map h,a.hard⟩

theorem fromMapped {g' : Frame α M D' g.d}
    (wf : WellFormed L t) (a : Closes L (mapPayload h t) u' g') :
    ∃ m p, Closes L t m p := by
  have out := finish_here (w:=mapPayload h t) (u:=u') (v:=[]) (f:=g')
    (by rw [List.append_nil];exact a.ending)
  obtain ⟨d,z,here,_,tail⟩ := finished_of_map out
  have empty : z=[] := List.map_eq_nil_iff.mp tail
  subst z
  obtain ⟨v⟩ := here.display wf
  exact ⟨v.pre,v.frame,v.eq.trans (List.append_nil _),v.valid,
    by rw [←v.kind];exact a.hard⟩

theorem stop (s : GSH.Sites.Scale) (h : D → D') (wf : WellFormed L t) :
    lastBound s L (mapPayload h t)=lastBound s L t := by
  by_cases closed : ∃ m p, Closes L t m p
  · obtain ⟨m,p,q⟩ := closed
    rw [lastBound.last (mapped h q),lastBound.last q,halt,halt,headAt,mapPayload_letters]
    rfl
  have no : ¬∃ m p, Closes L (mapPayload h t) m p := by
    rintro ⟨_,_,a⟩
    exact closed (fromMapped wf a)
  rw [lastBound.whole _ no,lastBound.whole _ closed,headAt,mapPayload_letters]
  rfl

end
end GSH.Joining.Labels
