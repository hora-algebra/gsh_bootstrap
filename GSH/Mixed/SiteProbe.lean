module

public import GSH.Mixed.CenterProbe

@[expose] public section

/-!
The chart of §13 as regular marked tests. The actual scalar
is immaterial for the tests of sites and posts. No agreement
between the two sides of a split is required here.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Probe
open Geom Avoider
open scoped Classical
noncomputable section

variable {α M D V A : Type} {g : RawScale} {d L : Nat}
variable (s : GSH.Sites.Scale)

theorem future {f : Tape α M D d → Nat → A}
    (p : Probe f) (C : GSH.Sites.Coding A) :
    Probe (fun t => GSH.Sites.Minima.future s C (f t)) := by
  apply p.localize 0 (61*s.g)
  intro t n u m _ e
  apply propext
  apply GSH.Sites.Minima.forward
  intro i small
  exact e _ (by omega)

theorem delayed {f : Tape α M D d → Nat → Prop}
    (p : Probe f) (k : Nat) :
    Probe (fun t b => ∃ i, f t i ∧ b=i+k) := by
  apply ((minimum k).two (p.sub k) And).iff
  intro t b
  constructor
  · rintro ⟨small,h⟩;exact ⟨_,h,by omega⟩
  · rintro ⟨i,h,rfl⟩; exact ⟨by omega,by rw [Nat.add_sub_cancel];exact h⟩

theorem replaces {f : Tape α M D d → Nat → Prop} (p : Probe f) :
    Probe (fun t b => ∃ i, f t i ∧ GSH.Sites.replaces s i b) := by
  have h := somewhere (p:=fun t b k =>
    s.δ≤k+2*s.R ∧ (∃ i, f t i ∧ b=i+k)) (s.δ+5*s.R)
    (fun k _ => (p.delayed k).map (fun v => s.δ≤k+2*s.R ∧ v))
  apply h.iff
  intro t b

  constructor
  · rintro ⟨k,hi,lo,i,z,rfl⟩
    exact ⟨i,z,by unfold GSH.Sites.replaces;omega⟩
  · rintro ⟨i,z,lo,hi⟩
    have := s.enough
    exact ⟨b-i,by omega,by omega,i,z,by omega⟩

variable {s} (T : Action α M V) (R : Raw α g) (w : Wide s g.d L)
variable (ha : Listed α) (hm : Listed M) (hd : Listed D)
variable (C : Code α M) (stop : Tape α M D g.d → Nat)
    (ruler : Tape α M D g.d → Ruler s)

include ha hm in
theorem raw :
    Probe (fun t => (Tape.timeline T R s C t (stop t) (ruler t)).signal) := by
  apply ((pos.add (61*s.g)).two ((observed T ha hm R).future s C) And).iff
  intro t i
  change _ ↔ i+61*s.g < (Tape.letters t).length+1 ∧ _
  exact and_congr (by omega) Iff.rfl

include w ha hm hd

theorem post :
    Probe (fun t b => Tape.WellFormed L t ∧
      (Tape.timeline T R s C t (stop t) (ruler t)).line.post b=true) := by
  apply ((compulsory T R w ha hm hd).delayed (s.δ+3*s.R)).iff
  intro t b
  rw [GSH.Sites.Raw.required]
  change _ ↔ _ ∧ ∃ i, Tape.compulsory T R s t i ∧ b=i+s.δ+3*s.R
  simp only [Nat.add_assoc]
  constructor
  · rintro ⟨i,⟨a,c⟩,e⟩;exact ⟨a,i,c,e⟩
  · rintro ⟨a,i,c,e⟩;exact ⟨i,⟨a,c⟩,e⟩

theorem site :
    Probe (fun t b => Tape.WellFormed L t ∧
      (Tape.timeline T R s C t (stop t) (ruler t)).line.site b=true) := by
  have add := (center T R w ha hm hd).delayed (s.δ+3*s.R)
  have old := (raw T R ha hm C stop ruler).delayed (s.δ+s.R)
  have block := replaces s (center T R w ha hm hd)
  have valid := guarded (syntax_regular (d:=g.d) ha hm hd L)
  apply (valid.two (add.two (old.two block (fun a b => a ∧ ¬b)) Or) And).iff
  intro t b
  rw [GSH.Sites.Raw.detected]
  by_cases h : Tape.WellFormed L t
  · simp only [h,true_and,GSH.Sites.Raw.site,GSH.Sites.Raw.insert,
      GSH.Sites.Raw.base,GSH.Sites.Raw.caught,GSH.Sites.place,Nat.add_assoc]
    rfl
  simp [h]

end
end GSH.Mixed.Cold.Probe
