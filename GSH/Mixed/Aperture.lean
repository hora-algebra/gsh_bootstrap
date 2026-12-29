module

public import GSH.Mixed.Limited

@[expose] public section

/-!
Equal central apertures up to an actual elapsed bound. This uses
all compulsory age entries, including age zero at a just-shortened
arrival, before considering any official installation.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

variable {a c z : PortRef α M V D₀ b Aux g.d}


namespace Coupled
variable {packet : Pay.Packet (Content p M V)}
variable (h : Coupled F r w v)
include h

theorem post (later : r≤i) (small : m<elapsed (F.changed w) r i)
    (a : F.newer w i m=some packet) : F.newer v i m=some packet := by
  obtain ⟨j,c,k,l,e,t,b,rfl⟩ := Almanac.witnessed a
  have after : r≤j := by
    apply Nat.le_of_not_gt
    intro bad
    have lo : block (F.changed w) j≤block (F.changed w) r :=
      (F.changed w).label_mono (Nat.le_of_lt bad)
    rcases t with ⟨g,_⟩|⟨_,_,z⟩
    · omega
    unfold elapsed at small z
    omega
  have tt : AtAge (F.changed v) j i m := by
    unfold AtAge
    rw [←h.attend after,←h.age after e]
    exact t
  rw [Almanac.newer_visit (h.valid.mp k) e tt l,←h.text,b]
  rfl

theorem newAt (later : r≤i) (small : m<elapsed (F.changed w) r i) :
    F.newer w i m=F.newer v i m := by
  cases e : F.newer w i m with
  | some _ => exact (h.post later small e).symm
  | none =>
    cases z : F.newer v i m with
    | none => rfl

    | some _ =>
      rw [h.age (Nat.le_refl _) later] at small
      have l := h.symm.post later small z
      rw [e] at l
      contradiction

end Coupled
namespace Dossier

namespace Passage
variable (h : Passage F S x S₁ t)
include h


theorem elapsed_at (j : Nat) :
    elapsed (F.changed (S.script (x++t))) S₁.first (S.position (x++t) (x.length+j))=
    elapsed (F.changed (S₁.script t)) S₁.first (S₁.position t j) := by
  rw [h.pos]
  exact h.pair.age (Nat.le_refl _) (bounds S₁.past t j).1

theorem span_le (j : Nat) : S₁.span F t j≤S.span F (x++t) (x.length+j) := by
  rw [span,span,capElapsed,capElapsed,ite_eq_left h.valid,ite_eq_left h.ok,←h.elapsed_at]
  have g : block (F.changed (S.script (x++t))) S.first≤
      block (F.changed (S.script (x++t))) S₁.first := (F.changed _).label_mono h.after
  unfold elapsed
  omega

theorem shared (j : Nat) : Pay.Tape.Shared (S₁.span F t j)
    (S.uncut F (x++t) (x.length+j)) (S₁.uncut F t j) := by
  intro m low
  have a := Nat.lt_of_lt_of_le low (h.span_le j)
  rw [uncut,uncut,Pay.Tape.advance,Pay.Tape.advance,ite_eq_left low,ite_eq_left a,h.pos]
  rw [span,capElapsed,ite_eq_left h.valid] at low
  apply h.pair.newAt (bounds _ _ _).1
  rw [h.pair.age (Nat.le_refl _) (bounds _ _ _).1]
  exact Nat.lt_of_lt_of_le low (Nat.min_le_right _ _)

theorem aperture_same (bound : z₀.mode.width p.L≤S₁.span F t j) :
    S.aperture F (x++t) (x.length+j) z₀=S₁.aperture F t j z₀ := by
  funext m
  rw [aperture,aperture,Pay.Tape.cut,Pay.Tape.cut]
  split
  · next low => exact h.shared j m (Nat.lt_of_lt_of_le low bound)
  rfl

theorem span_pos (late : S₁.first<S₁.position t j) :
    0<S₁.span F t j ∧ 0<S.span F (x++t) (x.length+j) := by
  suffices e : 0<S₁.span F t j from ⟨e,Nat.lt_of_lt_of_le e (h.span_le j)⟩
  rw [span,capElapsed,ite_eq_left h.valid]
  exact Nat.le_min.mpr ⟨Nat.lt_trans p.L.age p.L.window,elapsed_pos late⟩

end Passage

end Dossier
end
end GSH.Mixed.Cold

