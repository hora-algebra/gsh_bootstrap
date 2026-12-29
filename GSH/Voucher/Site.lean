module

public import GSH.Survivors.Paid

@[expose] public section

/-!
At a low offer the whole mathematical support and preceding
projection are fixed before either physical age is chosen.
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


structure LowSite (K : Control R) (u : Word A) (B : Barrier) where
  offer : (R.layout u).Offers (.low B)
  pitch : Nat
  line : High.Line A
  support : R.Support u B.lo B.hi pitch line
  large : 200≤R.top (R.count line pitch B.lo B.hi)
  bulky : B.bulky ↔ 1000≤R.top (R.count line pitch B.lo B.hi)
  hard : B.bulky=false → R.hard u B.lo B.hi

namespace LowSite
variable {B : Barrier}

theorem exists_of (K : Control R) (offer : (R.layout u).Offers (.low B)) :
    Nonempty (LowSite K u B) := by
  obtain ⟨pitch,line,h,lo,bulk,hard⟩ := (R.mem u B).mp offer.1
  exact ⟨⟨offer,pitch,line,h,lo,bulk,hard⟩⟩

variable (W : LowSite K u B)

def run : Geom.Run A := ⟨B.lo,B.hi,W.pitch,W.line⟩

theorem yes : W.run.Yes R u (2*K.pre) := by
  have := K.margins
  have := g.positive
  have := K.wide
  exact Run.support_size W.support (by
    have := ((R.layout u).sized B W.offer.1)
    have := this.thick
    change B.lo + 2*K.pre + 2*g.d ≤ B.hi
    omega)

def slice : Slice K u W.run := place K W.yes

def entranceData := entrance W.run R W.slice.prior

def outgoing := displacement K W.run u W.slice.prior

theorem width : 200≤R.top (W.run.count R) := W.large

end LowSite
end
end GSH.Fixture

