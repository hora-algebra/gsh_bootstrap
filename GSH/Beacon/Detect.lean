module

public import GSH.Beacon.Estimate

@[expose] public section

/-!
A detector on the arm seeing the target. Only its own incidence,
test, available prediction lists and relative displacement are
inputs. In particular neither the other test nor the full
displacement occurs in reject.
-/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
open Mixed.PacketSpec
variable {A : Type} {p : Param}
open Mix.Microscopic
variable {B n : Nat}
namespace Channel
variable (D : Channel (A → Prop) B n) {k t x c d b : Int} {s : Fin n}
  {a : A} {v : D.Raw} {L : Prop} {F : A → Prop} {R : D.Raw → Prop}

def reject (d : Int) (a : A) (L : Prop) (R : D.Raw → Prop) :=
  L ∧ ∃ v, R v ∧ ∃ G, D.read d v G ∧ G a

theorem catches (hit : D.hitX (t-d) F s)
    (localOK : L) (yes : F a) (read : R v) (pred : v.sees t) :
    D.reject d a L R :=
  ⟨localOK,_,read,F,D.found hit pred,yes⟩

theorem wrong (hit : D.hitX (t-d) F s)
    (no : ¬(L ∧ F a)) (bad : D.reject d a L R) :
    ∃ a b c v, b≠a ∧ D.hitX (t-c) a s ∧ R v ∧ D.read c v b := by
  obtain ⟨l,v,h,G,e,y⟩ := bad
  exact ⟨F,G,d,v,fun eq => no ⟨l,eq ▸ y⟩,hit,h,e⟩

def laterSet (name : Option D.Raw) (x c : Int) (vis : Int → Prop) (v : D.Raw) :=
  match name with
  | none => D.later x c vis v
  | some w => w=v

def earlierSet (name : Option D.Raw) (M : Int → Prop) (Z : D.Coarse k)
    (δ x c : Int) (v : D.Raw) :=
  match name with
  | none => x≤c ∧ D.earlier M Z δ x c v
  | some w => w=v

theorem later_cost {c : Fin n → Int} {vis : Fin n → Int → Prop} {p x : Int}
    (name : Option D.Raw) (sites : Mix.Small (fun r => ∃ s, vis s r) B)
    (labels : ∀ s, ∃ i : D.Mark, D.hitY (c s-p) i ∧ i.2=s) :
    D.limited (fun s => D.laterSet name x (c s) (vis s)) (1+B) 5 := by
  cases name with
  | none =>
    exact D.reduced (D.later_bound (h:=x) sites labels) (fun _ _ x => x) (by omega) (by omega)
  | some w =>
    exact D.reduced (D.single w) (fun _ _ x => Eq.symm x) (by omega) (by omega)

theorem earlier_cost {c : Fin n → Int} {M : Int → Prop} {δ x : Int} {Z : D.Coarse k}
    (name : Option D.Raw) (sep : Separate k c) (hk : 0≤k)
    (ok : name=none → D.Clears M Z δ x c)
    (labels : ∀ s, ∃ u, Next M (c s) u ∧ ∃ i : D.Mark, D.hitY (u-c s) i ∧ i.2=s) :
    D.limited (fun s => D.earlierSet name M Z δ x (c s)) (1+B) 5 := by
  cases name with
  | none =>
    by_cases seen : ∃ s, x≤c s
    · obtain ⟨s,y⟩ := seen
      obtain ⟨u,m,_⟩ := labels s
      obtain ⟨t,ht⟩ := next_exists m.1 (Int.le_trans y m.2.1)
      exact D.reduced (D.earlier_bound sep hk ht (ok rfl) labels)
        (fun _ _ h => h) (by omega) (by omega)
    · exact ⟨fun _ => False,Mix.Small.empty fun _ h => h,
        Mix.Small.empty (by rintro s ⟨v,h,_⟩; exact seen ⟨s,h.1⟩)⟩
  | some w =>
    exact D.reduced (D.single w) (fun _ _ x => Eq.symm x) (by omega) (by omega)

end Channel

end
end GSH.Beacon
