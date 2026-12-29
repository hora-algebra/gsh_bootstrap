module

public import GSH.PortBridge.NoHigh
public import GSH.Mooring.Ports

@[expose] public section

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

variable {length : Nat}
    {G₀ : Hot.Agenda T p (Highlights.Alphabet k s b) Keys Origins Fields e.early.d.toNat}
    {δ₀ : (G₀.queries length).Reader} {ask : Wake.Request δ₀ k.post}
    {feed : Y → δ₀.Display}

variable {J₀ : Wake.Source length δ₀ k.post}
    {forms : Forms D δ₀}

variable {B₃ : Barrier} {W' : LowSite (P.control N reserve letter) w₂ B₃}
    {α' : k.Opening} {ω' : Incidence.Closing D M V} {post' : k.post} {title' : Y}
    {w' : N.Arm}
    (h' : W'.Issued start α' ω' post' title' l' w')
open CountClock.Machine

local notation "actual" => h.trial.join z₁ z₂
local notation "part" => h.trial.resume z₁

theorem low_small (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat)
    (hit : h'.Activated actual z₂ Q₂ part)
    (west : Trial.WestLow K₀ actual h.trial.a (block W l w) Q₁)
    (east : Trial.EastLow K₀ actual h'.trial.b part (block W' l' w') Q₂)
    (other : Geom.Group.Between K₀ actual Q₁ Q₂ ∨ (Q₁=Q₂ ∧ l.tag≠w'.tag))
    (soft : ((K₀).kind (Q₂.run.count R₀)).hard=false) : B₃.bulky=false := by
  have data := PanelRead.area P N reserve letter s f b
  have left : l.face.age N.s=Q₁.x := by rw [west.same];exact h.asLeft.age
  have right : w'.face.age N.s=Q₂.y := by rw [east.same];exact h'.asRight.age
  rcases other with mid|⟨rfl,diff⟩
  · obtain ⟨_,_,d⟩ := data.edges h.left h.primary h'.right h'.other left right mid
    exact hit.oneSide (data.contact east.east.good (tgt:=.long w') d h'.right (Sender.literal ..) right)
      rfl soft
  have cnt := data.contact west.west.good (src:=.long l) (tgt:=.long w') h.left h'.right left right
  exact hit.small cnt (fun _ e₁ e₂ => diff (Option.some.inj (e₁.trans e₂.symm))) soft

end Issued
end LowSite
end
end GSH.Fixture

