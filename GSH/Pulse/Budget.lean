module

public import GSH.Pulse.Select

@[expose] public section

/-!
The table is fixed before the placement and inspection parameters,
including the type of exceptional starts. One choice of trial works
for all extra readings and all ends.
-/
set_option autoImplicit false
namespace GSH.Pulse
open GSH.High GSH.Scan GSH.Avoider GSH.Mix.Period
open scoped Classical
noncomputable section
variable {A M V C E H D : Type} {n k i j a m : Nat} {τ t x y o u r : Int}
  {F : High.Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}
  {T : Action A M V} {v : High.Vector M n} {z : Flags n}


def Ready (B : Table T C n) (a : Nat) : Prop :=
  ∀ {H : Type} (R : Rule C V H M n), Controlled R a →
    ∀ (g : Int → Int → M) (P : Process) (p : Path), P.Valid p 0 n →
    ∀ c : Offer C V, ∃ j, j+4<n ∧ ∀ r b v y, Replay P g r p b j v y →
      (v=tape g p n ∧ y=last g r p n ∧ (p (j+1)).raw=(b (j+1)).raw ∧
        ∀ i, j < i → i < n → p (i+1)=b (i+1)) ∨
      ∀ z, Starts z j → Sends T c none (issue B R v z)

theorem choose (hm : Listed M) (hv : Listed V) (hc : Listed C) (c₀ : C)
    (T : Action A M V)
    (add : ∀ x y, ∃ z, T.plus x z=y) (a : Nat) :
    ∃ n, 4≤n ∧ ∃ B : Table T C n, Ready B a := by
  let c := fun x y => (add x y).choose
  have cc : ∀ x y, T.plus x (c x y)=y := fun x y => (add x y).choose_spec
  obtain ⟨n,size,lab,beta,ok⟩ := local_choice hm hc hv c₀ T.zero
    (2*a) (cancel T c)
  let B : Table T C n := ⟨c,cc,lab,beta⟩
  refine ⟨n,size,B,?_⟩
  intro H R small g P p run req
  obtain ⟨l,e,spec⟩ := small
  obtain ⟨j,lt,_,wins⟩ := ok g P p run req.x req.y req.cmd l [] (by simp;omega)
  refine ⟨j,lt,?_⟩
  intro r b v y re
  rcases wins r b v y re with eq|⟨clean,w₁,w₂⟩
  · exact .inl eq
  right
  intro z start
  apply issue_default B R req _ w₁ w₂
  apply Classical.byContradiction
  intro no
  obtain ⟨q,mem,hit⟩ := spec v z j start (by omega) no
  exact clean q mem hit

def actual (B : Table T C n) (R : Rule C V H M n) (F : High.Frame n τ k)
    (f : Line A) (t : Int) (p : Path) :=
  issue B R (tape (block T f) p n) (flags F t p)

def Preserves (B : Table T C n) (R : Rule C V H M n) (F : High.Frame n τ k)
    (c : Offer C V) (f h : Line A) (t u x y r : Int) (w b : Path) :=
  (actual B R F h u b=actual B R F f t w ∧
    last (block T h) (y+r) b n=last (block T f) (x+r) w n) ∨
  Sends T c none (actual B R F h u b)

theorem ordinary {B : Table T C n} (ready : Ready B a) (R : Rule C V H M n)
    (small : Controlled R a) (src : Track Z f t w)
    (sm : SmallBefore F w n) (c : Offer C V) :
    ∃ q : Family n, q.late=false ∧ q.h.val+4<n ∧
    ∀ {h : Line A} {u b x y r}, Physical.Band F q 0 x → Physical.Band F q 0 y →
      Track Z h u b → SmallBefore F b q.h.val →
      PriorOK T q.h.val b h (tape (block T f) w n) (w q.h.val).bit →
      EqualCaps F q.h.val t u x y → Aligned f h x y 0 (30*F.N) → r≤25*F.N →
      Preserves B R F c f h t u x y r w b := by
  obtain ⟨j,lt,win⟩ := ready R small (block T f) _ w src.valid c
  let q : Family n := ⟨⟨j,by omega⟩,false⟩
  refine ⟨q,rfl,lt,?_⟩
  intro h u b x y r xb yb run above prior caps same hi
  have rep := early_replay run (xb.plain rfl) (yb.plain rfl) rfl prior caps same hi
  rcases win _ _ _ _ rep with ⟨e,e',s,d⟩|pay
  · left
    have a : SmallBefore F w j := fun i h => sm i (by omega)
    have eqp := flags_eq a above caps (by
      intro i low ul
      rcases Nat.eq_or_lt_of_le low with rfl|lo
      · simp only [High.rebase] at s
        omega
      have := congrArg Step.raw (d i lo ul)
      simp only [High.rebase] at this
      omega)
    exact ⟨by rw [actual,actual,e,eqp],e'⟩
  · exact .inr (pay _ (no_flags above u))

end
end GSH.Pulse
