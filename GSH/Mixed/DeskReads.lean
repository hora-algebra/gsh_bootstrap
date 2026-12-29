module

public import GSH.Mixed.Desk

@[expose] public section

/-!
Assemble the local answers without guessing a winning payment
or inspecting any episode after its target.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Desk
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M V D P U I K J Q : Type} {d : Nat}
variable {F : Rules α M D P U I K V d} (B : Desk F Q J) (T : Action α M V)
variable (A : Round (Geom.Symbol α M D d) Q J V)
variable {s : State α M D P U d} {a : GSH.Pay.Tape K} {i : I} {v : GSH.Pay.Answer K U}

def Reads (m : Seat α M D P U K d) (q : Q) :=
  ∀ x y, m.state.front.bare=x++y → x≠[] →
    A.step q x y=B.site T m x.length (decide (y=[]))

variable {A B T} {q : Q}

namespace Reads
variable (ok : B.Reads T A ⟨s,a⟩ q)
include ok

theorem before {x y : Geom.Tape α M D d} (full : s.front.bare=x++y)
    (silent : ∀ n, n<x.length → B.focus ⟨s,a⟩ n=none) :
    A.Earlier T q x y := by
  intro l r e ne pos
  have cmp : l.length<x.length := by
    rw [e,List.length_append]
    have : 0<r.length := Nat.pos_of_ne_zero (fun z => pos (List.eq_nil_of_length_eq_zero z))
    omega
  have more : r++y≠[] := fun h => pos (List.append_eq_nil_iff.mp h).1
  have actual := ok l (r++y) (by rw [full,e,List.append_assoc]) ne
  rw [actual,site,silent _ cmp]
  simp [event,more]

theorem win (yes : F.localChoice s a=some (i,v)) :
    A.Visible T q (Wire.bare (F.frontCut s i)) (F.beforeStop s i) ((F.page s).correction i) := by
  have ne := F.nonempty yes
  have eq := F.between yes
  have current := ok _ _ eq ne
  rw [span yes,site,B.hit yes] at current
  exact .inr ⟨ne,ok.before eq (fun n h => B.earlier yes (by rw [span yes] at h; exact h)),
    by rw [current]; rfl⟩

theorem origin (yes : F.localChoice s a=some (i,v)) (regular : ¬(F.page s).ends i) :
    (A.step q (Wire.bare (F.frontCut s i)) (F.beforeStop s i)).fresh=
      some (B.origin ⟨s,a⟩ i v) := by
  rw [ok _ _ (F.between yes) (F.nonempty yes),span yes,site,B.hit yes]
  simp [event,regular]

theorem idle (no : F.localChoice s a=none)
    (empty : s.front.bare=[] → (F.page s).closing=T.zero) :
    A.Visible T q s.front.bare [] (F.page s).closing := by
  by_cases e : s.front.bare=[]
  · exact .inl ⟨e,empty e⟩
  have eq : s.front.bare=s.front.bare++[] := (List.append_nil _).symm
  have data := ok _ _ eq e
  rw [site,B.miss no] at data
  exact .inr ⟨e,ok.before eq (fun _ _ => B.miss no _),by simp [data,event]⟩

end Reads
end
end GSH.Mixed.Hot.Desk
