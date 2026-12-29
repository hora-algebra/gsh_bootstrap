module

public import GSH.Mixed.Signals

@[expose] public section

/-!
The break criterion, alignment and candidates using the
preliminary active delimiter. The nominal alignment search
uses equality of the whole bounded observation, so no
enumeration of bi-infinite phases is required.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Probe
open Geom Avoider GSH.Sites
open scoped Classical
noncomputable section

variable {α M D V : Type} {d : Nat} {g : RawScale}
variable {s : GSH.Sites.Scale} {T : Action α M V} {R : Mixed.Raw α g}

theorem here {f : Tape α M D d → Nat → Decorated α M} (p : Probe f) (s : GSH.Sites.Scale) :
    Probe (fun t b => Here s (f t) b) := by
  have h := somewhere (p:=fun t b i => 0<i ∧ i<s.g ∧
      Per (f t) (b-100*s.R) b i ∧ f t b ≠ f t (b-i))
      s.g (fun i _ => ((p.period (100*s.R) 0 i).two (p.two (p.sub i) Ne)
        (fun u v => 0<i ∧ i<s.g ∧ u ∧ v)))
  apply ((minimum (100*s.R)).two (h.two (p.unmarked (100*s.R) 0) And) And).iff
  intro t b
  constructor
  · rintro ⟨a,⟨i,_,k⟩,y⟩
    exact ⟨⟨a,i,k⟩,y⟩
  · rintro ⟨⟨a,i,k,u,t⟩,clean⟩
    exact ⟨a,⟨i,Nat.le_of_lt u,k,u,t⟩,clean⟩

theorem broken (T : Action α M V) (R : Mixed.Raw α g) (s : GSH.Sites.Scale)
    (ha : Listed α) (hm : Listed M) : Probe (Tape.broken (D:=D) T R s) :=
  pos.two ((observed T ha hm R).here s) And

theorem ordinary {f : Tape α M D d → Nat → Decorated α M} (p : Probe f)
    (R : Mixed.Raw α g) {l : Nat} (wide : 2*g.d≤l) :
    Probe (fun t b => ordinaryOffset R (f t) b l) := by
  apply p.localize l 0
  intro t n u m _ b
  by_cases h : ∃ q z, View g.d (underlying (f t)) n l q z
  · obtain ⟨q,z,a⟩ := h
    exact ordinary_agree a wide b
  have a : ¬ ∃ q z, View g.d (underlying (f u)) m l q z := by
    rintro ⟨q,z,c⟩
    exact h ⟨q,z,c.congr (fun i hi => congrArg Prod.fst (b i hi).symm)⟩
  rw [ordinaryOffset,ordinaryOffset,dite_eq_right h,dite_eq_right a]

def NearPort (p : Kind → Nat → Prop) (t : Tape α M D d) (b : Nat) :=
  ∃ a : Tape.Port t b, p a.k (a.place+10*d-b)

theorem port (p : Kind → Nat → Prop) : Probe (NearPort (α:=α) (M:=M) (D:=D) (d:=d) p) := by
  have h := somewhere (α:=α) (M:=M) (D:=D) (d:=d)
    (p:=fun t b i => i≤b ∧ Exposed (fun k n => p k (n+10*d-i)) t (b-i))
    (10*d) (fun i _ => (minimum i).two ((exposed (fun k n => p k (n+10*d-i))).sub i) And)
  apply h.iff
  intro t b
  constructor
  · rintro ⟨i,small,le,k,j,y,r,out,w,u⟩
    refine ⟨⟨_,_,_,_,_,out,w,by omega,by omega⟩,?_⟩
    change p k (b-i+min j.val (Tape.delay r)+10*d-b)
    rw [show b-i+min j.val (Tape.delay r)+10*d-b=min j.val (Tape.delay r)+10*d-i by omega]
    exact u

  · rintro ⟨a,w⟩
    have := a.lower
    have := a.upper
    refine ⟨b-a.x,by omega,by omega,?_⟩
    rw [show b-(b-a.x)=a.x by omega]
    refine ⟨_,_,_,_,a.read,a.active,?_⟩
    unfold Tape.Port.place at w
    dsimp only
    rw [show min a.j.val (Tape.delay a.rest)+10*d-(b-a.x) =
      a.x+min a.j.val (Tape.delay a.rest)+10*d-b by omega]
    exact w

end
end GSH.Mixed.Cold.Probe
