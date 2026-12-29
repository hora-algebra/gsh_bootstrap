module

public import GSH.Mainstay.Pairing

@[expose] public section

/-!
The only early data in addition to a common receiver are
the input trim and a single mark test. Their coincidence
is forced by the verified title on the left arm.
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


structure Agreed (P : Area k) (N : r.System Y c) (reserve : Nat) (letter : A)
    (w : N.Arm) (cut : Nat) (word : Word A) (B : Geom.Group A) (p : Geom.Prior)
    (start : Y → Entrance e.early.d.toNat) : Prop where
  ending : Geom.Group.East (P.control N reserve letter) word B cut
  ok : B.run.Ready (P.control N reserve letter) word p
  low : N.low w.tag
  offers : ∃ l z, N.Pair l w ∧ 0≤z ∧
    (B.run.count (P.chart N reserve letter):Int)=l.face.sum N.s w.face z ∧
    start (N.data l.tag).extras=entrance B.run (P.chart N reserve letter) p

namespace Agreed
variable {start : Y → Entrance e.early.d.toNat}
    (h : Agreed P N reserve letter w a₁ w₁ B₁ p₁ start)
include h

theorem matchable (t : Agreed P N reserve letter w a₂ w₂ B₂ p₂ start)
    (slide : Geom.Slide R₀ w₁ w₂ a₁ a₂) :
    LowMatch P N reserve letter w w₁ w₂ a₁ a₂ B₁.run B₂.run p₁ p₂ := by
  obtain ⟨l,z,u,lo,eq,left⟩ := h.offers
  obtain ⟨v,r,j,vlo,eq',left'⟩ := t.offers
  rw [u.same] at left
  rw [j.same] at left'
  exact ⟨⟨h.low,⟨_,_,u,eq⟩,⟨_,_,j,eq'⟩⟩,AlignedTail.actual slide h.ending t.ending,
    h.ok,t.ok,left.symm.trans left',u.long eq h.low lo,j.long eq' t.low vlo⟩


theorem age : 200≤N.s.theta (B₁.run.count R₀) := by
  obtain ⟨_,_,u,lo,eq,_⟩ := h.offers
  exact u.long eq h.low lo

theorem entrance_eq :
    start (N.data w.tag).extras=entrance B₁.run R₀ p₁ := by
  obtain ⟨_,_,u,_,_,eq⟩ := h.offers
  rw [←u.same]
  exact eq

end Agreed
end
end GSH.Fixture

