module

public import GSH.Mixed.Geom.LowGuard
public import GSH.Voucher.Physical

@[expose] public section

/-! At a genuine physical low placement the exact selected panel,
not merely an existential panel at the same coordinate, has the same
ordered past and output in every continuation. This also holds on
bulky placements. A nonbulky placement yields a full power bound. -/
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
variable {q : Int} {N : r.System Y c}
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

variable {Keys Origins Objects Fields : Type}
variable {I : Inquiry (Geom.Symbol A M (Highlights.Alphabet k s b) e.early.d.toNat) Fields V}
variable {reader : I.Reader} {door : Interface reader k.post}
variable {f : Defaults D M V}
variable {Y₀ : Meter (P.control N reserve letter)}
variable {start : Y → Entrance e.early.d.toNat}
variable {readout : Y → reader.Display}




variable {Q₁ Q₂ Z : Geom.Group A} {z₁ z₂ : Word A}
    {L₁ L₂ : Trial.Cut A}

variable {B₀ : Barrier}

variable {W : LowSite (P.control N reserve letter) w₁ B₀}
variable {ω : Incidence.Closing D M V} {post : k.post} {title : Y}

namespace LowSite

namespace Issued
variable (h : W.Issued start α ω post title l w)

include h

variable {Data : Type}

theorem history (view : Trial.East R₀ h.trial w₂) (y : Geom.Run A → Geom.Prior → Data) :
    (W.slice.panel T y).SamePrefix ((place K₀ (h.division.applied view).good.1).panel T y) := by
  obtain ⟨Z,yes,same⟩ := Geom.Panel.Actual.original (V₀:=W.slice.panel T y)
    (W.slice.actual T y) h.division rfl view rfl
  have eq := yes.same_run ((place K₀ (h.division.applied view).good.1).actual T y)
    same.run.symm
  rwa [←eq]

theorem narrow (low : w.face.top≤490 ∨ l.face.top≤490) : B₀.bulky=false := by
  cases eq : B₀.bulky
  · rfl
  have big : 1000≤(R₀).top (W.run.count R₀) := W.bulky.mp eq
  rw [Area.turn] at big
  obtain ⟨_,_,a,b⟩ := h.wide (by omega)
  omega

theorem held (view : Trial.East R₀ h.trial w₂) (small : B₀.bulky=false)
    (y : Geom.Run A → Geom.Prior → Data) :
    Geom.Protected R₀ ((K₀).project w₁ T y) ((K₀).project (h.trial.apply w₂) T y)
      (W.slice.panel T y).stop (Trial.reach (ground N reserve)) :=
  ((W.slice.actual T y).protected_low W.offer small h.placed rfl rfl
    (P.covariant N reserve letter) view rfl (fun _ _ _ _ _ => rfl)).1

theorem suffix (view : Trial.East R₀ h.trial w₂) (small : B₀.bulky=false)
    (y : Geom.Run A → Geom.Prior → Data) :
    Geom.Protected R₀ (W.slice.right T y)
      ((place K₀ (h.division.applied view).good.1).right T y) 0
      (Trial.reach (ground N reserve)) :=
  (h.history view y).remaining (h.held view small y)

end Issued
end LowSite
end
end GSH.Fixture
