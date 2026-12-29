module

public import GSH.Mixed.Geom.FixedRead
public import GSH.Mixed.Geom.SmoothMap

@[expose] public section

/-! Forgetting auxiliary alphabet components leaves the delayed
letter observation, active status and port placement unchanged. -/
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


theorem active (h : D → D') (t : Geom.Tape α M D g.d) (b : Int) :
    Active (mapPayload h t) b ↔ Active t b := by
  constructor
  · rintro ⟨_,_,_,_,fin,a⟩
    obtain ⟨_,_,z,_⟩ := finished_of_map fin
    exact z.active a
  rintro ⟨_,_,_,_,fin,a⟩
  exact (fin.map h).active a

theorem away (h : D → D') (t : Geom.Tape α M D g.d) :
    delay (mapPayload h t)=delay t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a <;> simp only [mapPayload,List.map_cons,Symbol.mapPayload,delay] at * <;>
      simp only [ih]

theorem scan_eq (h : D → D') (t : Geom.Tape α M D g.d) (T : Action α M V) (z : Option M) :
    Geom.Tape.scan T z (mapPayload h t)=Geom.Tape.scan T z t := by
  induction t generalizing z with
  | nil => rfl
  | cons a t ih =>
    cases a <;> simp only [mapPayload,List.map_cons,Symbol.mapPayload,Geom.Tape.scan] at * <;>
      simp only [ih]

theorem base_eq (h : D → D') (t : Geom.Tape α M D g.d) (T : Action α M V) (a : α) :
    base T a (mapPayload h t)=base T a t := by
  funext i
  rw [base,base,decorated,decorated,scan_eq]

theorem sight (h : D → D') (t : Geom.Tape α M D g.d) (T : Action α M V) (R : Raw α g) :
    observed T R (mapPayload h t)=observed T R t := by
  funext i
  simp only [observed,signal,bridge,active,base_eq]
  by_cases clean : t.Active (i:Int) ∧
      ∃ p, 0<p ∧ p≤g.d ∧ Clean (base T R.letter t) (i-3*g.d) (i+10*g.d+1) p <;>
    simp only [clean,ite_true,ite_false]


theorem port (h : D → D') (p : Port t i) :
    ∃ r : Port (mapPayload h t) i, r.place=p.place ∧ (r.forced ↔ p.forced) := by
  refine ⟨⟨p.x,p.k,p.j,h p.data,_,p.read.map h,p.active,p.lower,p.upper⟩,?_,Iff.rfl⟩
  unfold Port.place
  dsimp only
  rw [away]

theorem prior (p : Port (mapPayload h t) i) :
    ∃ r : Port t i, r.place=p.place ∧ (r.forced ↔ p.forced) := by
  obtain ⟨_,_,z,_,e⟩ := finished_of_map p.read
  refine ⟨⟨p.x,p.k,p.j,_,_,z,p.active,p.lower,p.upper⟩,?_,Iff.rfl⟩
  unfold Port.place
  dsimp only
  rw [←e,away]

end
end GSH.Joining.Labels
