module

public import GSH.Mixed.Domain

@[expose] public section

/-!
Admit the requested finite state if its displacement test
has a witness. Use the empty genesis otherwise. Historical
spellings are chosen independently of the continuation.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section

variable {α M D P V W : Type} {d L : Nat}
variable {q : Inquiry (Symbol α M D d) W V}

structure Handoff (L : Nat) (c : q.Reader) (P : Type) where
  ad : Admission α M D d
  sound : ∀ ⦃i p⦄, ad.accepts i p → History L p
  request : Fin (3*d+1) → Kind → D → P → c.C.Prefix

namespace Handoff
variable {c : q.Reader}
variable (G : Handoff L c P)

def gate : Interface c P :=
  ⟨fun i k z r => G.ad.restore c i (G.request i k z r)⟩

def witness (i : Fin (3*d+1)) (k : Kind) (z : D) (r : P) :=
  (G.ad.legal c i (G.request i k z r)).choose

theorem history (i k z r) : History L (G.witness i k z r) :=
  G.sound (G.ad.legal c i (G.request i k z r)).choose_spec.1

theorem accepted (i k z r) : G.ad.accepts i (G.witness i k z r) :=
  (G.ad.legal c i (G.request i k z r)).choose_spec.1

theorem reinstated (i k z r) : c.C.act (G.witness i k z r)=G.gate.reset i k z r :=
  (G.ad.legal c i (G.request i k z r)).choose_spec.2

theorem admissible {i k z r} (h : G.ad.Admits c i (G.request i k z r)) :
    c.C.act (G.witness i k z r)=G.request i k z r :=
  (G.reinstated i k z r).trans (G.ad.chosen c h)

variable {Z : Type}

theorem read_any {i k z r} {p} (eq : c.C.act p=G.gate.reset i k z r)
    (x y : Tape α M D d) :
    q.pending (G.witness i k z r++x) y=q.pending (p++x) y ∧
      q.now (G.witness i k z r++x)=q.now (p++x) := by
  have h := (G.reinstated i k z r).trans eq.symm
  exact ⟨(c.at_later _ _ _).symm.trans
    ((congrArg (fun s => c.pending (c.C.run s x) y) h).trans (c.at_later _ _ _)),
    by rw [←c.now_act,←c.now_act,←c.C.run_act,←c.C.run_act,h]⟩

theorem segment (i k z r) {t : Wire α M D P d} (h : Tape.WellFormed L t) :
    Segment L (G.witness i k z r++Wire.bare (Tape.cutSeal t).1) :=
  (G.history i k z r).extend (Wire.front_segment h)

end Handoff
end
end GSH.Mixed.Cold
