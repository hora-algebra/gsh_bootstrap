module

public import GSH.PowerTrials.Ordinary

@[expose] public section

/-!
The arithmetic offer for each extra sweep has a testable
left seal and a compatible scalar supplied on the right.
Neither test needs to know the nominal displacement of any
other arm.
-/
set_option autoImplicit false
namespace GSH.PowerTrials
open Pinning Pulse Stages Physical High
open Pinning.Assembly
variable {A M V E C H : Type} {T : Avoider.Action A M V}
    {K : Kit T C} {P : Config E K.n K.τ}
    {j : P.J} {X : Input K P j} {B : Assembly P A K.k}
    {veto display : Int → Prop} {z : Int}
    {q : Family K.n} {c : Pulse.Offer C V} {f : Line A}
    {R : Rule C V H M K.n} {b : P.B} {u x y o : Int}
    {i : Fin P.copies} {t : B.F.Tag}

variable {r : Role K.n} {m α δ : Int} {U : Int → Int → Prop}
    {D : B.Draft z r j b u} {p : Point B z} {W : Protection B veto display}

def Mode (B : Assembly P A K.k) (r : Role K.n) (m : Int) :=
  (r=.inner ∧ ∃ q, 0<q ∧ q≤P.Q₀ ∧ m=q*K.τ) ∨
  ((r=.outer ∨ r=.positive) ∧ m=(B.F.lev K.n).L)

theorem Mode.ext (a : Mode B r m) : Pinning.Assembly.Extra r := by
  intro f eq
  rcases a with ⟨e,_⟩|⟨e|e,_⟩ <;> simp [e] at eq

theorem Mode.phase (a : Mode B r m) {req : Request D}
    (g : req.Issued i t x y) : B.stored t.1%m=z%m ∧
      compatiblePhase B.F t y (B.stored t.1) m := by
  have s : B.sent t.1 z := g.2.2.2.2.2.2.2.2
  have l := g.1.2.2.1
  have e := g.1.2.2.2.2
  have f : (B.F.info t).1=r := congrArg Prod.fst g.1.1
  suffices h : B.stored t.1%m=z%m ∧ compatiblePhase B.F t y z m from
    ⟨h.1,fun a v => h.1.trans (h.2 a v)⟩
  rcases a with ⟨rfl,q,p,b,rfl⟩|⟨h,rfl⟩
  · exact ⟨B.all_small s p b,inner_scalar B.extra l e f p b⟩
  · have k : (B.F.info t).1=.outer ∨ (B.F.info t).1=.positive := by rw [f];exact h
    exact ⟨B.all_levels s k,exact_scalar B.extra l e k⟩

noncomputable abbrev Batch (X : Input K P j) (B : Assembly P A K.k)
    (f : Line A) (z m : Int) (U : Int → Int → Prop) :=
  ExtraChoice T (core X B).Z K.D B.F.D f z m U K.m

namespace Batch
variable {a : Batch X B f z m U}

noncomputable def order (a : Batch X B f z m U) (D : B.Draft z r j b u)
    (w : Mode B r m) (p : Point B z) (W : Protection B veto display) : Request D where
  e := X.put a.data (some a.details)
  early := X.earlier _ _
  hint := ⟨0,Nat.lt_of_lt_of_le (by decide : 0<4) K.large⟩
  fit := fun f h => (w.ext f h).elim
  word := []
  good := fun f h => (w.ext f h).elim
  tail := p.tail
  mode := p.mode
  bounds := p.bounds
  spare := W.spare
  keys := W.keys
  few := W.few

variable {w : Mode B r m}

theorem uses (a : Batch X B f z m U) (D : B.Draft z r j b u)
    (w : Mode B r m) (p : Point B z) (W : Protection B veto display) :
    (order a D w p W).Uses W :=
  ⟨rfl,rfl⟩

theorem passive (a : Batch X B f z m U) (D : B.Draft z r j b u)
    (w : Mode B r m) (p : Point B z) (W : Protection B veto display)
    (d : Digit P.D α) (i : Fin P.copies) :
    ∃ t x y, (order a D w p W).Issued i t x y ∧
      (∀ s, veto s → ¬B.marked s t.1) ∧ B.Aphase t.1=α ∧ D.Region α x := by
  obtain ⟨t,x,y,g,safe,phase,_⟩ := (uses a D w p W).passive d i
  exact ⟨t,x,y,g,safe,phase,g.region w.ext phase⟩

theorem usable (g : (order a D w p W).Issued i t x y) (d : U x δ) :
    extraLeft T (core X B).Z (X.get (B.F.info t).2) (X.details (B.F.info t).2)
      (B.stored t.1) m δ (cut f 0 δ) ∧
    compatiblePhase B.F t y (B.stored t.1) m ∧
    ∀ h, Mix.Period.Same 0 (30*B.F.N) (shift f δ) h → (core X B).right t h y := by
  obtain ⟨step,ok⟩ := w.phase g
  refine ⟨?_,ok,?_⟩
  · have b := a.sender _ _ d
    rw [g.1.1]
    change extraLeft _ _ (X.get (X.put _ _)) (X.details (X.put _ _)) _ _ _ _
    rw [X.data,X.record]
    exact ⟨b.1,b.2.1,fun h z' p e r c => b.2.2 h z' p e r (step.symm.trans c)⟩
  · intro h mem
    refine ⟨g.1.2.2.2.1,?_⟩
    change fullRows _ _ _ (X.get (B.F.info t).2).rows h y
    rw [g.1.1]
    change fullRows _ _ _ (X.get (X.put _ _)).rows h y
    rw [X.data,show y=z-x from by have := g.1.2.2.2.2;omega]
    exact a.receiver _ _ d h mem

end Batch
end GSH.PowerTrials

