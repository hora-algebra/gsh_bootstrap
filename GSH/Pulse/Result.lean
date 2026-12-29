module

public import GSH.Pulse.Choose

@[expose] public section

/-!
The two parts of (17.1c). A result can be used to evaluate a later
translation, with the true linear part computed in the same order as
on the input. Only the last product is continued to a later point.
-/
set_option autoImplicit false
namespace GSH.Pulse
open GSH.High GSH.Scan GSH.Avoider GSH.Mix.Period
open scoped Classical
noncomputable section
variable {A M V C E H D : Type} {n k i j a m : Nat} {τ t x y o u r : Int}
  {F : High.Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}
  {T : Action A M V} {v : High.Vector M n} {z : Flags n}


structure Result (C V H M : Type) (n : Nat) where
  signal : Local C V H M n
  tail : Letters M

namespace Result
variable (T : Action A M V) (s : Result C V H M n)

def product := stamp T s.signal.data s.tail
def beta (g : M) := s.signal.b (T.mul s.tail.1 g,s.tail.2)
def action (v : V) (g : M) := T.plus (T.act v (T.mul (s.product T) g)) (s.beta T g)

theorem acts {c : Offer C V} {a : Option H}
    (assoc : ∀ i j k, T.mul (T.mul i j) k=T.mul i (T.mul j k))
    (send : Sends T c a s.signal) (g : M) : s.action T c.x g=c.y := by
  have d := send.2.2 (T.mul s.tail.1 g,s.tail.2)
  simp only [action,product,beta,stamp,assoc]
  exact d

end Result
variable (B : Table T C n) (R : Rule C V H M n)

def evalAt (F : High.Frame n τ k) (f : Line A) (t : Int) (w : Path) (e : Int) :
    Result C V H M n :=
  ⟨actual B R F f t w,last (block T f) e w n⟩

theorem product_true (p : Track Z f t w) (le : (F.lev n).M≤r) :
    (evalAt B R F f t w r).product T=block T f 0 r := by
  simp only [Result.product,evalAt,actual,issue_data]
  exact stamp_exact T p le

theorem payment {c : Offer C V} {a : Option H}
    (p : Track Z f t w) (le : (F.lev n).M≤r) (e : r≤x)
    (assoc : ∀ i j k, T.mul (T.mul i j) k=T.mul i (T.mul j k))
    (send : Sends T c a (actual B R F f t w)) :
    T.plus (T.act c.x (block T f 0 x))
      ((evalAt B R F f t w r).beta T (block T f r x))=c.y := by
  have d := (evalAt B R F f t w r).acts T assoc send (block T f r x)
  rw [Result.action,product_true B R p le] at d
  have := p.bounds n (Nat.le_refl n)
  rw [show block T f 0 x=T.mul (block T f 0 r) (block T f r x) by
    unfold block; rw [cut_add (i:=r) (by omega) e,T.append]]
  exact d

theorem determined (p : Track Z f t w) (q : Track Z h t b)
    (le : (F.lev n).M≤r) (word : Same 0 r f h) :
    evalAt B R F f t w r=evalAt B R F h t b r := by
  obtain ⟨a,d⟩ := visible_data T p q le word
  have eq : flags F t w=flags F t b := by
    funext i
    have ee := prefix_eq p q (Nat.le_refl n)
      (fun _ l u => word _ l (by omega)) (.inl rfl)
      (i:=i.val+1) i.isLt
    simp only [flags,ee]
  rw [evalAt,evalAt,actual,actual,a,d,eq]

/-- Alternative diagnoses never need to agree on the last product
when the direct prescription works for every last letter. -/
def Compatible (T : Action A M V) (c : Offer C V)
    (truth candidate : Result C V H M n) :=
  candidate=truth ∨ Sends T c none candidate.signal

theorem at_result {c : Offer C V}
    (ok : Preserves B R F c f h t u x y r w b) :
    Compatible T c (evalAt B R F f t w (x+r)) (evalAt B R F h u b (y+r)) := by
  rcases ok with ⟨a,d⟩|p
  · left;rw [evalAt,evalAt,a,d]
  · exact .inr p

end
end GSH.Pulse
