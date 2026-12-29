module

public import GSH.Mainstay.Offer
public import GSH.Mixed.EarlyBound

@[expose] public section

/-!
The monoid threshold is fixed before the physical count
widths. The preassigned observer cycle may be chosen much
later, after the projected tape alphabet.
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


structure Products (M : Type) where
  order : Nat
  positive : 0<order
  allows : ∀ {A V : Type} {g : RawScale} {R : Raw A g}
    (T : Avoider.Action A M V) (P : Geom.Control R),
    order≤P.τ₀ → order∣g.period → Geom.Stable T P

theorem products (hm : Listed M) : Nonempty (Products M) := by
  obtain ⟨τ,pos,p⟩ := Cold.calibrate hm
  exact ⟨⟨τ,pos,p⟩⟩

namespace Products
variable (μ : Products M)

def depth (L : Orbit.Lamp A) := max μ.order (2*L.Q.toNat+2)

def prepare (k : First e) (h : 2*(μ.depth L:Int)*L.Q≤G.pad) : Area k :=
  area k (μ.depth L) (Nat.le_max_right ..) (from_pad _ h e)

theorem stable (N : r.System Y c) (res : Nat) (letter : A)
    (mature : μ.order≤P.τ) (step : μ.order∣r.W.toNat) :
    Geom.Stable T (P.control N res letter) :=
  μ.allows _ _ mature (Nat.dvd_trans step (RecordView.Linked.order N res))

end Products
end
end GSH.Fixture

