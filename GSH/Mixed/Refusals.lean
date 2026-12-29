module

public import GSH.Mixed.Inspection

@[expose] public section

/-!
The challenge tests involve no election simulation, even in
the presence of weak comparisons against a paired port.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall Hot Hot.Booklet GSH.Control
open PacketSpec (Param)
open Hot.Agenda (key)
open scoped Classical
noncomputable section
variable {A K Y V M D : Type} {p : Param} {d : Nat} {F : FrameTimes} {U : Beacon.Tables p}
  {B : List A → Booklet p K Y V} {w : Bool} {i j : Nat}


namespace Inspection
variable (h : Inspection B) (F : FrameTimes) (U : Beacon.Tables p) (w : Bool)
include h


theorem hidden :
    Span (fun t i j => (B t).Hidden F (key w i) (j+1)) := by
  have e := (h.role w).left.two (h.role false).right (fun a b =>
    (a=.visit ∧ b=.slot) ∨ a=.slot ∧ b=.visit)
  apply (e.two (h.expires_late w F.near) (fun a b => a ∧ ¬b)).iff
  intro t i j _ _
  exact and_congr Iff.rfl Nat.not_lt

theorem signing : Span (fun t i j => (B t).sign U (key w i) (j+1)) :=
  (h.message w).left.two h.active.right (fun a b => Beacon.Signed U a.row b.column)

theorem effective :
    Span (fun t i j => ¬(B t).expires (key w i) (j+1) ∧ (B t).sign U (key w i) (j+1)) :=
  (h.expires_span w).two (h.signing U w) (fun a b => ¬a ∧ b)

theorem past :
    Span (fun t i j => (B t).PastRefusal F U (j+1) (key w i)) :=
  (h.passed w).two ((h.hidden F w).two (h.effective U w) (fun a b => ¬a ∧ b)) And

omit h in
theorem low (w : Bool) {i j : Nat} (e : i≤j) : key w i≤j+1 := by
  cases w
  · exact Nat.add_le_add_right e _
  exact Nat.zero_le _

theorem weak_after :
    Span (fun t i j => (B t).WeakRefusal F (key w i) (j+1)) := by
  have e := (h.role w).left.two (h.role false).right (fun a b => a=.visit ∧ b=.slot)
  apply ((e.two (h.upTo F.near w) And).two (h.active.right.map Message.weak) And).iff
  intro t i j l _
  apply and_congr _ Iff.rfl
  have b := (B t).ordered (Nat.le_trans (low w l) ((B t).forward _))
  change (_ ∧ _) ∧ _ ↔ _ ∧ _ ∧ _ ∧ (B t).clock (key w i)≤(B t).clock ((B t).notice (j+1)).last+F.near
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c,by omega⟩,fun ⟨a,b,c,_⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem weak_before :
    Span (fun t i j => (B t).WeakRefusal F (j+1) (key w i)) := by
  have e := (h.role w).left.two (h.role false).right (fun a b => b=.visit ∧ a=.slot)
  apply ((e.two ((h.expires_late w F.near).map Not) And).two
    ((h.message w).left.map Message.weak) And).iff
  intro t i j l _
  apply and_congr _ Iff.rfl
  have b := (B t).ordered (low w l)
  exact ⟨fun ⟨⟨a,c⟩,d⟩ => ⟨a,c,Nat.le_trans b (Nat.le_add_right ..),Nat.not_lt.mp d⟩,
    fun ⟨a,b,_,d⟩ => ⟨⟨a,b⟩,Nat.not_lt.mpr d⟩⟩

theorem reject_before :
    Span (fun t i j => (B t).Reject F U (j+1) (key w i)) := by
  apply (((h.message w).left.map Message.present).two
    ((h.past F U w).two (h.weak_before F w) Or) And).iff
  intro t i j l _
  apply and_congr Iff.rfl
  apply or_congr Iff.rfl
  have no : ¬ (B t).FutureRefusal F U (j+1) (key w i) :=
    fun m => Nat.not_lt_of_ge (Nat.le_trans (low w l) ((B t).forward _)) m.1
  exact ⟨Or.inl,fun e => e.resolve_right no⟩

variable (u : Designated B)
include u

theorem pending :
    Span (fun t i j => j+1≤((B t).request (key w i)).pos ∧
      ¬(B t).exempt (key w i) (j+1)) := by
  have e := (u.flags w).left.two (h.role false).right
    (fun flag kind => (flag,kind))
  have d := ((u.graph w).beyond Span.positive).two
    ((u.graph w).beyond h.align) Prod.mk
  apply (d.two e (fun z x => z.1 ∧
    ¬(x.2=.visit ∧ (x.1.2 ∨ x.1.1 ∧ z.2)))).iff
  intro t i j _ _
  have m := u.within t (key w i)
  let v := ((B t).request (key w i)).pos
  constructor
  · rintro ⟨⟨k,_,_,rfl,late⟩,no⟩
    refine ⟨late,?_⟩
    rintro ⟨a,b|⟨c,q⟩⟩
    · exact no ⟨a,.inl b⟩
    exact no ⟨a,.inr ⟨c,_,Nat.le_of_lt late,m,rfl,q.symm⟩⟩
  rintro ⟨late,no⟩
  have l : j<v := late
  refine ⟨⟨_,Nat.le_of_lt l,m,rfl,l⟩,?_⟩
  rintro ⟨a,b|⟨c,k,_,_,rfl,q⟩⟩
  · exact no ⟨a,.inl b⟩
  exact no ⟨a,.inr ⟨c,q.symm⟩⟩

theorem future :
    Span (fun t i j => (B t).FutureRefusal F U (key w i) (j+1)) := by
  apply ((h.passed w).two ((h.pending w u).two
    ((h.hidden F w).two (h.effective U w) (fun a b => ¬a ∧ ¬b)) And) And).iff
  intro t i j _ _
  exact ⟨fun ⟨a,⟨b,d⟩,c,e⟩ => ⟨a,b,c,d,e⟩,fun ⟨a,b,c,d,e⟩ => ⟨a,⟨b,d⟩,c,e⟩⟩

theorem reject_after :
    Span (fun t i j => (B t).Reject F U (key w i) (j+1)) := by
  apply ((h.active.right.map Message.present).two
    ((h.weak_after F w).two (h.future F U w u) Or) And).iff
  intro t i j l _
  apply and_congr Iff.rfl
  have no : ¬ (B t).PastRefusal F U (key w i) (j+1) :=
    fun m => Nat.not_lt_of_ge (Nat.le_trans (low w l) ((B t).forward _)) m.1
  exact ⟨Or.inr,fun e => e.resolve_left no⟩

end Inspection
end
end GSH.Mixed.Cold
