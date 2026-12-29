module

public import GSH.PowerTrials.Supply

@[expose] public section

/-!
Universal replay and angular disagreement on the moving extra
arms. The nominal displacement controls the arithmetic. The
actual displacement controls the prefix test.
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

open Scan
open scoped Classical
noncomputable section

def West (X : Input K P j) (B : Assembly P A K.k) (t : B.F.Tag)
    (x δ m : Int) (p : Word A) :=
  B.F.L t x ∧ Pinning.Assembly.Extra (B.F.info t).1 ∧
  extraLeft T (core X B).Z (X.get (B.F.info t).2) (X.details (B.F.info t).2)
    (B.stored t.1) m δ p

def East (X : Input K P j) (B : Assembly P A K.k) (t : B.F.Tag)
    (y m : Int) (h : Line A) :=
  (core X B).right t h y ∧ compatiblePhase B.F t y (B.stored t.1) m

theorem Batch.selected {a : Batch X B f z m U} {w : Mode B r m}
    (g : (Batch.order a D w p W).Issued i t x y) (d : U x δ) :
    West X B t x δ m (cut f 0 δ) ∧
    ∀ h, Mix.Period.Same 0 (30*B.F.N) (shift f δ) h → East X B t y m h := by
  obtain ⟨send,phase,recv⟩ := Batch.usable g d
  have ext : Pinning.Assembly.Extra (B.F.info t).1 := by
    rw [g.1.1];exact w.ext
  exact ⟨⟨g.1.2.2.1,ext,send⟩,fun h c => ⟨recv h c,phase⟩⟩

theorem West.replay {h : Line A} (R : Rule C V H M K.n)
    (west : West X B t x δ m (cut f 0 δ)) (east : East X B t y m h)
    (sum : x+y=z) {ρ : Int} (high : δ≤ρ) :
    (X.details (B.F.info t).2).result T (core X B).B R (block T f δ ρ)=
      (core X B).out R f z ρ :=
  extra_exact _ _ sum west.1 west.2.2 east.2 (spec (core X B).Z f z) high

theorem West.fire (west : West X B t x δ m (cut f 0 δ)) (z : Int) :
    (X.get (B.F.info t).2).query.fire (tape (block T f) (track (core X B).Z f z) K.n)
      (flags B.F.toFrame z (track (core X B).Z f z)) := by
  have n : (B.F.lev K.n).M≤δ := west.2.2.2.1
  have := (B.F.general (Nat.le_refl K.n)).upper
  exact west.2.2.1.2 f z _ (by rw [cut_len];congr 1;omega) (spec (core X B).Z f z)

theorem West.cross {t' : B.F.Tag}
    (act : Physical.Info K.n E → Physical.Info K.n E → Directed C V H)
    (ne : t≠t') (west : West X B t x δ m (cut f 0 δ))
    (east : B.F.R t' y) (near : Physical.Near B.F.N B.F.D x y z) :
    (core X B).recorded act (B.F.read z) (tape (block T f) (track (core X B).Z f z) K.n)
      (flags B.F.toFrame z (track (core X B).Z f z)) =
      some (act (B.F.info t) (B.F.info t')) := by
  rw [B.F.cross ne west.1 east near,Core.recorded,Pulse.filter,ite_eq_left]
  have f₀ := west.fire z
  have neq := west.2.1
  generalize e : (B.F.info t).1=r₀ at *
  cases r₀ with
  | ordinary j => exact (neq j rfl).elim
  | _ => exact f₀

end
end GSH.PowerTrials

