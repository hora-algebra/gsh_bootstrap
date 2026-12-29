module

public import GSH.Ledger.Stock

@[expose] public section

/-!
Copy indices can now be used for every later collection
of sparse losses. The address veto is charged to the tag,
not to a choice of representation for that tag.
-/
set_option autoImplicit false
namespace GSH.Ledger
open Stages LowPulse Reservoir Pack
variable {k c : Nat} {δ : Int} {E U : Fin 2 → Type} {D : Demand 2}
    {a : Ready E D δ k c} {H G C : Type} {p : LowPulse.Keys a H G C}
    {r : Payload a U}

noncomputable section
open Classical
namespace Layout
variable (L : Layout p r)
    {x y z : L.Piece} {t u : a.T} {f : Form} {w v i j : Int}

structure Batch (L : Layout p r) (w : Int) (i : Fin 2) (e : E i) (b : U i) where
  tag : Fin c → (a.P i).T
  left : Fin c → L.Piece
  right : Fin c → L.Piece
  issued : ∀ j, L.Request w i e b j (tag j) (left j) (right j)

theorem batch (w : Int) (v : Digit L.sizes.order w)
    (i : Fin 2) (e : E i) (b : U i) : Nonempty (L.Batch w i e b) := by
  have q := L.cover w v i e b
  exact ⟨fun j => (q j).choose,fun j => (q j).choose_spec.choose,
    fun j => (q j).choose_spec.choose_spec.choose,
    fun j => (q j).choose_spec.choose_spec.choose_spec⟩

namespace Batch
variable {L} {i : Fin 2} {e : E i} {b : U i} (m : L.Batch w i e b)

def whole (j : Fin c) : a.T := ⟨i,m.tag j⟩

theorem injective (j j' : Fin c) (eq : m.whole j=m.whole j') : j=j' := by
  have e₀ : m.tag j=m.tag j' := eq_of_heq (Sigma.mk.inj eq).2
  have x := (m.issued j).2.2.1
  rw [e₀,(m.issued j').2.2.1] at x
  exact x.symm

theorem sparse {P : a.T → Prop} {n : Nat} (s : Mix.Small P n) :
    Mix.Small (fun j => P (m.whole j)) n :=
  s.inverse m.whole (fun _ h => h) (fun i j _ _ => m.injective i j)

theorem few :
    Mix.Small (fun j => L.banned (m.whole j) (m.right j)) 2 := by
  apply (m.sparse (L.cost w)).implies
  intro j h
  obtain ⟨_,_,_,l,u,d⟩ := m.issued j
  exact L.veto_loss l u d h

theorem active {e : E 0} {b : U 0} (m : L.Batch w 0 e b)
    (f : L.free (L.decode w) e) (j : Fin c) :
    allowed (p:=p) (m.tag j) := L.granted (m.issued j) f

end Batch
end Layout
end
end GSH.Ledger

