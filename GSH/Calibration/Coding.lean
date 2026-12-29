module

public import GSH.Realm.Ground
public import GSH.Mixed.Move

@[expose] public section

/-!
An external hard-reset state can be supplied after the control
reader is frozen. It is a separate finite slot, leaving all
observed early labels fixed.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces Terminal
variable {A M V J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {π : CountClock.Plan J H S.tag}
    {d z reach Ys width margin x y m : Int}

variable {e : Line C a} {k : First e} {r : Level k}
    {i : Int} {b j : Nat}

open CountClock
variable {q u v : Int} {N : r.System Y c}
    {l l' w : N.Arm} {src : N.Sender} {tgt : N.Receiver}
    {α : k.Opening} {β : k.Closing} {γ : k.Label}
    {Aux : Type}

variable {s : GSH.Sites.Scale} {ρ : Pitch r.plan}
    {δ : Int} {F : Geom.Run A} {P : Area k} {reserve : Nat} {letter : A}
    {witness : Defaults D M V}

open Mixed.Cold
variable {B₁ B₂ : Geom.Group A} {F₁ F₂ : Geom.Run A}
    {p₁ p₂ : Geom.Prior} {a₁ a₂ : Nat} {w₁ w₂ : Word A}

local notation "R₀" => P.chart N reserve letter
local notation "K₀" => P.control N reserve letter

variable {State : Type} {cycle : Cold.Cycle State} {π₀ keep : Nat}
    {budget : Cold.Budget cycle e.early.d.toNat P.τ keep}


def Area.more (P : Area k) (sz : Nat) : Area (k.more sz) :=
  ⟨P.pre,P.τ,P.ample,P.bounded,P.early,P.small⟩

namespace Calibration

structure Coding (X : Type) where
  size : Nat
  put : X → Fin (size+1)
  read : Fin (size+1) → X
  recover : ∀ x, read (put x)=x

theorem coding (h : Listed X) (fallback : X) : Nonempty (Coding X) := by
  obtain ⟨l,hl⟩ := h
  have occ (x : X) : ∃ j : Fin l.length, l.get j=x := List.mem_iff_get.mp (hl x)
  let put (x : X) : Fin (l.length+1) :=
    ⟨(occ x).choose.val,Nat.lt_succ_of_lt (occ x).choose.isLt⟩
  let read (z : Fin (l.length+1)) :=
    if h : z.val<l.length then l.get ⟨z.val,h⟩ else fallback
  refine ⟨⟨l.length,put,read,?_⟩⟩
  intro x
  unfold read
  rw [dite_eq_left (show (put x).val < l.length from (occ x).choose.isLt)]
  exact (occ x).choose_spec

theorem posts (C₀ : Cold.Capsule X) : Nonempty (Coding C₀.Prefix) :=
  coding C₀.functions (fun s => s)

end Calibration
end
end GSH.Fixture

