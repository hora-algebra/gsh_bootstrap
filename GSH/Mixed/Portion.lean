module

public import GSH.Mixed.Prefill

@[expose] public section

/-!
Restricting an old ledger to future payments. Every new
payment has the original eligibility comparisons against all
its earlier openings, including applications in the omitted
prefix. The ordered symbol indices change by the exact number
of removed symbols. The absolute comparison clock is retained.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Pay GSH.Control GSH.Beacon PacketSpec Avoider Cold
open scoped Classical
noncomputable section
variable {α M D : Type} {d : Nat} {I K U U' V : Type}
variable (L : Limits) (held : Option (Tape K))

def reserve (a : Tape K) := held.getD a

def applyCache (e : Offer K U) : Offer K U :=
  match held with
  | none => e
  | some c => prefill L c e

theorem unchanged (e : Offer K U) :
    (applyCache L held e).command=e.command := by
  cases held with
  | none => rfl
  | some c => exact prefill_mode _ _ _

theorem cached (a : Tape K) (e : Offer K U) :
    (applyCache L held e).run L a=e.run L (reserve held a) := by
  cases held with
  | none => rfl
  | some c => exact prefill_exact _ _ _ _

namespace Page
variable (B : Page I K U V) (f : U → U')

def portion (n : Nat) : Page I K U' V where
  ledger := { B.ledger with
    action := fun i => (applyCache L held (B.ledger.action i)).rename f
    valid := fun i => B.ledger.valid i ∧ n<B.pos i }
  pos i := B.pos i-n
  correction := B.correction
  closing := B.closing

theorem through (n : Nat) (i : I) :
    (B.portion L held f n).ends i ↔ B.ends i := by
  change (applyCache L held (B.ledger.action i)).command.mode=.terminalV ↔ _
  rw [unchanged];rfl

variable {t x : Geom.Tape α M D d}

theorem reduced {i : I} (z : B.legal (x++t) i) (past : x.length<B.pos i) :
    (B.portion L held f x.length).legal t i := by
  obtain ⟨a,b,c⟩ := z
  rw [List.length_append] at b
  have eq : (B.portion L held f x.length).pos i=B.pos i-x.length := rfl
  refine ⟨by omega,by omega,?_⟩
  by_cases v : B.ends i
  · rw [ite_eq_left v] at c
    rw [ite_eq_left ((B.through _ _ _ _ _).mpr v)]
    rw [List.length_append] at c
    exact ⟨by omega,ending (by omega) c.2⟩
  · rw [ite_eq_right v] at c
    rw [ite_eq_right (mt (B.through _ _ _ _ _).mp v),eq]
    rw [List.take_append,List.take_of_length_le (Nat.le_of_lt past),Geom.Tape.seals_append] at c
    omega

def Addressed (B : Page I K U V) :=
  ∀ i, B.ledger.valid i → B.ledger.E.hits i=applyAt (B.pos i)

theorem address (n : Nat) (h : B.Addressed) (i : I)
    (v : ((B.portion L held f n).board t).valid i) :
    ((B.portion L held f n).board t).E.hits i =
      applyAt (n+(B.portion L held f n).pos i) := by
  change B.ledger.E.hits i=applyAt (n+(B.pos i-n))
  rw [h _ v.1.1,Nat.add_sub_of_le (Nat.le_of_lt v.1.2)]

theorem future (h : B.Addressed) (ok : ∀ i, B.ledger.valid i → B.legal (x++t) i)
    (n : Nat) (positive : 0<n) (i : I) :
    ((B.portion L held f x.length).board t).active i (applyAt (x.length+n)) ↔

    B.ledger.active i (applyAt (x.length+n)) := by
  constructor
  · rintro ⟨m,k,e⟩;exact ⟨m,k.1.1,e⟩
  · rintro ⟨m,k,e⟩
    have a := (h _ k).symm.trans e
    have past : x.length<B.pos i := by unfold applyAt at a;omega
    exact ⟨m,⟨⟨k,past⟩,B.reduced L held f (ok _ k) past⟩,e⟩

end Page
end
end GSH.Mixed.Hot

