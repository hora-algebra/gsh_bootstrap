module

public import GSH.Necklaces.Equipment

@[expose] public section

/-! One additional finite field fixed before the lamp, period,
guards and count clock. It is read on the projection of a tag,
so different occurrences of the same tag cannot advertise
different values of this field. -/
set_option autoImplicit false
namespace GSH.Inscription
open GSH.Necklaces
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch GuardBook GuardScale
variable {A M V P R I J H E : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {h : Nat} {B : Before K D J h}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d u r δ m ℓ : Int}


variable {X : Type} {C : Equipment S D Q}

structure Labels (C : Equipment S D Q) (X : Type) where
  read : G.J → X
  write : ∀ b x, ∃ j, C.read j=b ∧ read j=x

namespace Labels

def stamp (Z : Labels C X) (t : S.tag) := Z.read (S.B.proj t.1)

theorem tag (Z : Labels C X) {role : Physical.Role K.n} {b : G.B} {j : G.J}
    {a : Int} {φ : S.B.Draft z role j b a} {req : Pinning.Assembly.Request φ}
    {i : Fin G.copies} {t : S.tag}
    (e : req.Issued i t x y) :
    Z.stamp t=Z.read j := by
  have proj : S.B.proj t.1=j :=
    (congrArg G.before (congrArg Prod.snd e.1.1)).trans req.early
  exact congrArg Z.read proj

end Labels

abbrev Ready (K : Service T p) (D : Beacon.Ports U n) (X : Type) :=
  Before K D (Header D M V × X) (quota D)

theorem ready (K : Service T p) (D : Beacon.Ports U n) (hv : Listed V)
    (hx : Listed X) (b y d : Int) :
    ∃ R : Ready K D X, b<R.b ∧ y<R.lamp.B ∧ d<R.stride :=
  Before.before K D ((Header.listed D ⟨_,K.mem⟩ hv).prod hx) _ b y d

abbrev Data (B : Ready K D X) :=
  Schema (Name B.cutoff A) (Stamp B.cutoff) (Out p M V)

def library (B : Ready K D X) (hv : Listed V) (r : Int) : Data B :=
  ⟨⟨max r 1000,by omega⟩,letters ⟨_,K.enum⟩ _,Listed.fin _,
    (response p ⟨_,K.mem⟩ hv).prod PacketSpec.bools⟩

def guarded (B : Ready K D X) (w : Data B) (a : Necklaces.Budget) :=
  deploy B w (fun b => Dispatch.last b.1.call) a

def binding (B : Ready K D X) (w : Data B) (a : Necklaces.Budget) :
    Binding (guarded B w a).config w := bind B w (fun b => Dispatch.last b.1.call) a

theorem copies (B : Ready K D X) (w : Data B) (a : Necklaces.Budget) :
    82+reserve n B.lamp.k<(guarded B w a).config.copies ∧
    a.losses+reserve n B.lamp.k<(guarded B w a).config.copies := by
  have q := (guarded B w a).room.1
  change a.losses+82+reserve n B.lamp.k<_ at q
  omega

theorem station (B : Ready K D X) (w : Data B) (a : Necklaces.Budget) (x₀ : X) :
    ∃ S : (guarded B w a).TypeOf, S.name=(fun b => b.1.call) ∧
      S.X.get=Prod.fst ∘ Prod.snd ∧ S.X.details=Prod.snd ∘ Prod.snd ∧
      S.F.D=B.stride ∧ ∃ C : Equipment S D B.cutoff, Nonempty (Labels C X) := by
  obtain ⟨S,u,g,h,d⟩ := (guarded B w a).make (fun b => b.1.call)
  refine ⟨S,u,g,h,d,⟨w,binding B w a,Prod.snd,?_,Prod.fst,?_,?_,?_,?_⟩,
      ⟨Prod.snd,fun b x => ⟨(b,x),rfl,rfl⟩⟩⟩
  · exact fun i j => ⟨(i,j),rfl,rfl⟩
  · exact fun b => ⟨(b,x₀),rfl⟩
  · exact fun i => congrFun u i
  · exact fun _ => rfl
  · exact Int.le_refl _

end
end GSH.Inscription
