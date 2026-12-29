module

public import GSH.Voucher.Physical
public import GSH.Mixed.Geom.Relabel

@[expose] public section

/-!
Deleting the external state leaves the original projected
panel, both on the input and on the residual suffix.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Mixed Mixed.Geom Avoider

variable {A M V D : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {a b i j d : Nat} {F G H : Run A} {u v : Word A} {p q : Geom.Prior}
    {T : Action A M V}
    {l r l' r' : List (Run A)}
    {t t' : Geom.Tape A M D g.d}
    {y y' : Run A → Geom.Prior → D}
    {U : Panel K u T t} {V₁ : Panel K v T t'}


namespace Slice
variable {D' : Type} (a : Slice K u F) (T : Action A M V)
    (y : Run A → Geom.Prior → D × D')

theorem bare_left :
    Cold.Wire.bare (a.left T y)=a.left T (fun J p => (y J p).1) :=
  K.relabel_interval u T y Prod.fst .first a.earlier _

theorem bare_right :
    Cold.Wire.bare (a.right T y)=a.right T (fun J p => (y J p).1) :=
  K.relabel_interval u T y Prod.fst (F.after K u a.prior) a.later _

end Slice

end
end GSH.Fixture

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


namespace Highlights
variable {g : RawScale} {R : Raw A g} (K₀' : Geom.Control R)
    (N : r.System Y c) (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat)
    (w₁ : Word A) {F : Geom.Run A} (u : Slice K₀' w₁ F)

theorem project_bare :
    Wire.bare (K₀'.project w₁ T (port N s f b R w₁))=
      K₀'.project w₁ T (labels N s f b R) :=
  K₀'.relabel_project w₁ T (port N s f b R w₁) Prod.fst

theorem left_bare :
    Wire.bare (u.left T (port N s f b R w₁))=u.left T (labels N s f b R) :=
  u.bare_left T _

theorem right_bare :
    Wire.bare (u.right T (port N s f b R w₁))=u.right T (labels N s f b R) :=
  u.bare_right T _

end Highlights
end
end GSH.Fixture

