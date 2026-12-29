module

public import GSH.Boundary.Force
public import GSH.Assimilation.Replay

@[expose] public section

/-! The clearance bit is not used to calculate the default
successor. Its actual threshold is recovered from the same right
coordinate even when the two powers have different lengths. -/
set_option autoImplicit false
namespace GSH.Boundary
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}

open Mix.Period High
variable {a b a' b' i' j' n₂ : Nat} {w w' : Word A}
    {W : Control R} {o o' : Run A → Prior → Y} {P₀ : Pins W}
    {A₀ : Timeline T R s C L Y} {x₀ : A}
open Mix.Tiles
variable {F' : Almanac T R s C L Y}
    {A₁ : Timeline T R s C L Y}
    {ha : WellFormed L t} {hb : WellFormed L u}
    {α β : Int} {p₁ p₂ c c' : Nat}

variable {U : Panel W w T t} {U' : Panel W w' T u}
    {aa bb nn n₁ i₁ : Nat}


def Key (W : Control R) (w : Word A) (a : Nat) :=
  ∃ (s : GSH.Sites.Scale) (i : Nat), s.g=g.d+1 ∧ rawKey R w s i ∧
    a+2*g.d≤i+2*W.pre ∧ i+20*s.g+30*g.d≤a

theorem Key.clear (key : Key W w a) (j : Nat) : ¬CentralEnd (T:=T) P₀ w o t a b j := by
  obtain ⟨s,i,align,read,lo,hi⟩ := key
  rintro ⟨U,_,h,_⟩
  have y := h.central.shifted.support
  have := h.central.shifted.live
  have late : i<U.run.lo := Nat.lt_of_not_ge (fun early => y.no_key align early (by omega) read)
  have := y.offset
  have := y.west_short (a:=a) (x:=2*W.pre) (by omega)
  have := h.central.xlow
  omega

theorem close
    (last : AtLast F) (fin : F.Final)
    (h : TwinSuffix T W w w' b bb o o' t u)
    (first : HighOrigin P₀ w o (F.actual t ha) n a b n₂ i)
    (other : HighOrigin P₀ w' o' (F.actual u hb) nn aa bb n₁ i₁)
    (early : W.coord w b≤F.stop t)
    (central : ∀ j, CentralEnd (T:=T) P₀ w o t a b j ↔
      CentralEnd (T:=T) P₀ w' o' u aa bb j) :
    Close F t u (W.coord w b) (W.coord w' bb) :=
  ⟨from_twin last fin ha hb first.fit early h,
    forward h first (aa:=aa) (fun j => (central j).mp),
    forward h.symm other (aa:=a) (fun j => (central j).mpr)⟩

def Land (F : Almanac T R s C L Y) (t : Tape A M Y g.d)
    (i a : Nat) (y : Int) :=
  ∃ k : Nat, (k:Int)=y+s.δ+300*s.R ∧ s.δ+200*s.R≤k ∧
    a+((F.line t).suffix a).receiveAt k=(F.line t).next i

theorem direct (ok : F.highOK S t i) (live : a≤F.stop t)
    (early : a≤(F.chart t).scalar i+s.R) (sum : (a-i:Int)+y=F.zeta t i) :
    Land F t i a y := by
  have e : i≤(F.chart t).scalar i := (F.P.range _ _ i).1
  have v := (F.actual t ok.1).ordinary_receive ok.2.1.2 ok.2.1.1 early live
  exact ⟨(F.chart t).scalar i+s.δ+300*s.R-a,by unfold Almanac.zeta at sum;omega,v⟩

theorem shifted (ok : F.highOK S t i) (live : a≤F.stop t)
    (power : GSH.Sites.Low s (observed T R t) k n)
    (start : k≤i+200*s.R) (bound : i+d+500*s.R≤n)
    (early : a≤(F.chart t).scalar i+d+s.R) (sum : (a-i:Int)-d+y=F.zeta t i) :
    Land F t i a y := by
  have e : i≤(F.chart t).scalar i := (F.P.range _ _ i).1
  have v := (F.actual t ok.1).shifted_receive ok.2.1.2 ok.2.1.1 power start bound early live
  exact ⟨(F.chart t).scalar i+d+s.δ+300*s.R-a,by unfold Almanac.zeta at sum;omega,v⟩

theorem Close.next (h : Close F t u a b)
    (l : Land F t i a y) (r : Land F u i' b y) :
    (F.line t).next i+b=(F.line u).next i'+a := by
  obtain ⟨k,e,p,l⟩ := l
  obtain ⟨k',e',_,r⟩ := r
  have same : k=k' := by omega
  subst k'
  rw [←l,←r,h.receive p]
  omega

end
end GSH.Boundary
