module

public import GSH.Cinder.Germ

@[expose] public section

/-!
The literal frame and phase record on an actual closing
give the script, including the entire common pattern up to
the output and the true end trim.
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

namespace Calibration.Phase

variable {Fields Keys Origins : Type} {length : Nat} {μ : Products M}
    {G₀ : Hot.Agenda T p (Highlights.Alphabet k s b) Keys Origins Fields e.early.d.toNat}
    {φ : Calibration.Phase G₀ length μ P}
    {N' : φ.System Y c}
    {W : LowSite (φ.area.control N' reserve letter) w₁ B₀}

variable {ask : Wake.Request φ.step.read φ.Post}
    {J₀ : Wake.Source length φ.step.read φ.Post}
    {α₀ : k.Opening} {ω₀ : Incidence.Closing D M V}
    {post₀ : φ.step.read.C.Prefix} {extra : Y}

local notation "K₂" => φ.area.control N' reserve letter
local notation "R₂" => φ.area.chart N' reserve letter

variable (strong : φ.special)

def account (t : Geom.Frame A M (Highlights.Alphabet k s b × φ.Post) e.early.d.toNat) :
    Range k s b :=
  ⟨(t.q,t.phase),t.endTrim,t.payload.1⟩

theorem literal (f : Defaults D M V)
    (ready : F.Ready K₂ w₁ p₁) (no : ((K₂).kind (F.count R₂)).right=false) :
    let t := F.frame K₂ w₁ p₁ T (Highlights.port N' s f b R₂ w₁ F p₁)
    (account (φ:=φ) t).Proper ∧
    (restore strong).witness t.endTrim t.kind t.payload.1 t.payload.2=
      (account (φ:=φ) t).script T length := by
  intro t
  have ok : t.Admissible (80*(ground N' reserve).base) := ready.admissible
  have valid : (account (φ:=φ) t).Proper := ⟨ok.positive,ok.primitive,ok.ends⟩
  have right : (Reading.direct N' (F.count R₂)).names.right=none := by
    rw [Area.kind,Reading.right_flag] at no
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp no)
  have post : t.payload.2=φ.enlarged.paint (account (φ:=φ) t).pattern :=
    Reading.assign_none _ right
  rw [post]
  exact ⟨valid,script_restored strong _ _ no valid⟩

end Calibration.Phase
end
end GSH.Fixture

