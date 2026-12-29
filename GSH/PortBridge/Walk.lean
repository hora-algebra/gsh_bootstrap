module

public import GSH.PortBridge.Prepared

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

local notation "actual" => h.trial.join z₁ z₂
namespace Mounted
variable {h} (mount : h.Mounted J₀ ask f feed forms)
include mount

variable {m₀ : Wake.Target G₀ k.post}
local notation "door" => Wake.port length δ₀ ask
local notation "engine₀" => Hot.Rules.engine (G₀.real (Handoff.witness (door))) T

theorem west (test : (G₀.queries length).Tests) (laws : Laws T)
    (span : Trial.WestLow K₀ (h.trial.join z₁ z₂) h.trial.a (block W l w) Z)
    (sound : J₀.Sound ask m₀
      (Geom.Control.project K₀ (h.trial.join z₁ z₂) T
        (Highlights.port N s f b R₀ (h.trial.join z₁ z₂)))) :
    let a := place K₀ span.west.good.1
    let o := Highlights.port N s f b R₀ (h.trial.join z₁ z₂)
    (engine₀).answer T m₀=
      ((door).gate.walk T (feed title)
        ((Z.run.frame K₀ (h.trial.join z₁ z₂) a.prior T (o Z.run a.prior)).emit++
          a.right T o)).2 := by
  intro a o
  obtain ⟨before,previous,seen,path,state⟩ := mount.toFed.onset span sound
  rw [h.chosen] at state
  unfold Engine.answer
  rw [(G₀.transfer (door)).realizes test laws seen]
  change ((door).gate.walk T (δ₀.C.act previous,m₀.value) m₀.state.unread).2=_
  let mid : Wire A M (Highlights.Alphabet k s b) k.post e.early.d.toNat :=
    (Z.run.frame K₀ (h.trial.join z₁ z₂) a.prior T (o Z.run a.prior)).emit
  let tail : Wire A M (Highlights.Alphabet k s b) k.post e.early.d.toNat := a.right T o
  have eq : m₀.state.unread=before++mid++tail := path
  rw [eq,List.append_assoc,(door).gate.walk_append,state]
  rfl

theorem east (test : (G₀.queries length).Tests) (laws : Laws T) (tail : Word A) :
    (engine₀).answer T (h.birth ask f feed tail)=
      ((door).gate.walk T (output (W:=W) (w:=w) ask f feed) (h.future s f b tail)).2 := by
  have seen := h.recognized (ask:=ask) (f:=f) (feed:=feed) mount.length_ok tail
  have ready := h.honest (ask:=ask) (f:=f) mount.length_ok mount.toFed.supported
  unfold Engine.answer
  rw [(G₀.transfer (door)).realizes test laws seen,ready.equal]
  rfl

end Mounted

end Issued
end LowSite
end
end GSH.Fixture

