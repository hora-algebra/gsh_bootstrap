module

public import GSH.Mixed.Offset

@[expose] public section

/-!
The output center and its compulsory flag are both tested at
the actual letter gap. The relative position of its underlying
break is available in the same table.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Probe
open Geom Avoider
open scoped Classical
noncomputable section

variable {α M D V : Type} {g : RawScale}
variable {s : GSH.Sites.Scale} (T : Action α M V) (R : Raw α g) {L : Nat}
variable (w : Wide s g.d L) (ha : Listed α) (hm : Listed M) (hd : Listed D)
include ha hm hd w

theorem relocate (p : Tape α M D g.d → Nat → Nat → Prop)
    (h : ∀ i, Probe (fun t b => p t b i)) :
    Probe (fun t c => Tape.WellFormed L t ∧ ∃ b,
      Tape.broken T R s t b ∧ Tape.adjust T R s t b=c ∧ p t b (c+10*g.d-b)) := by
  have q := somewhere (p:=fun t c i => i≤c+10*g.d ∧
      (Tape.WellFormed L t ∧ Tape.broken T R s t (c+10*g.d-i) ∧
        Tape.adjust T R s t (c+10*g.d-i)+10*g.d-(c+10*g.d-i)=i) ∧
      p t (c+10*g.d-i) i) (13*g.d)
    (fun i _ => ((minimum i).add (10*g.d)).two
      ((((displaced T R w ha hm hd i).two (h i) And).sub i).add (10*g.d)) And)
  apply q.iff
  intro t c
  constructor
  · rintro ⟨i,_,small,⟨s0,b,e⟩,k⟩
    have u := Tape.adjust_close T R s t (c+10*g.d-i)
    exact ⟨s0,_,b,by omega,by rw [show c+10*g.d-(c+10*g.d-i)=i by omega]; exact k⟩

  · rintro ⟨u,b,k,adj,y⟩
    have v := Tape.adjust_close T R s t b
    refine ⟨c+10*g.d-b,by omega,by omega,?_⟩
    rw [show c+10*g.d-(c+10*g.d-b)=b by omega]
    exact ⟨⟨u,k,by omega⟩,y⟩

theorem center :
    Probe (fun t : Tape α M D g.d => fun c => Tape.WellFormed L t ∧ Tape.center T R s t c) := by
  apply (relocate T R w ha hm hd (fun _ _ _ => True)
    (fun _ => guarded (Observable.fixed True))).iff
  simp only [Tape.center,and_true]
  exact fun _ _ => trivial

theorem compulsory :
    Probe (fun t : Tape α M D g.d => fun c => Tape.WellFormed L t ∧ Tape.compulsory T R s t c) :=
  relocate T R w ha hm hd _ (fun _ => forced)

theorem br (i : Nat) :
    Probe (fun t : Tape α M D g.d => fun c => Tape.WellFormed L t ∧ Tape.center T R s t c ∧
      c+10*g.d-Tape.br T R s t c=i) := by
  apply (relocate T R w ha hm hd (fun _ _ j => j=i)
    (fun j => guarded (Observable.fixed (j=i)))).iff
  intro t c
  constructor
  · rintro ⟨u,b,k,rfl,e⟩
    exact ⟨u,k.center,by rw [k.br_eq w]; exact e⟩
  · rintro ⟨u,k,e⟩
    exact ⟨u,_,k.br.1,k.br.2,e⟩

end
end GSH.Mixed.Cold.Probe
