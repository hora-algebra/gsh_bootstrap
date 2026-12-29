module

public import GSH.Boundary.Follows

@[expose] public section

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

open Assimilation

theorem joined
    (laws : Laws T) (last : AtLast F) (fin : F.Final)
    (h : TwinSuffix T W w w' b bb o o' t u)
    (first : HighOrigin P₀ w o (F.actual t ha) n a b n₂ i)
    (other : HighOrigin P₀ w' o' (F.actual u hb) nn aa bb n₁ i')
    (l : Plain F S t i (W.coord w b)) (r : Plain F S u i' (W.coord w' bb))
    (central : ∀ j, CentralEnd (T:=T) P₀ w o t a b j ↔
      CentralEnd (T:=T) P₀ w' o' u aa bb j)
    (west : Land F t i (W.coord w b) y) (west' : Land F u i' (W.coord w' bb) y) :
    Joined F S t u i i' (W.coord w b) (W.coord w' bb) := by
  have live : W.coord w b≤F.stop t :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) l.stop) (Nat.le_of_lt l.active.2.2.2.1)
  have together := close last fin h first other live central
  exact ⟨l,r,together.next west west',twin laws h⟩

theorem plain_land (l : Plain F S t i a)
    (pos : (a-i:Int)<S.F.N) (sum : (a-i:Int)+y=F.zeta t i) :
    Land F t i a y := by
  have := l.size
  have := F.space.facts
  have v : a≤F.stop t :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) l.stop) (Nat.le_of_lt l.active.2.2.2.1)
  exact direct l.active v (by have := l.start;unfold Almanac.zeta at sum
                              have : i≤(F.chart t).scalar i := (F.P.range _ _ i).1
                              omega) sum

theorem unshifted
    (laws : Laws T) (last : AtLast F) (fin : F.Final)
    (h : TwinSuffix T W w w' b bb o o' t u)
    (first : HighOrigin P₀ w o (F.actual t ha) n a b n₂ i)
    (other : HighOrigin P₀ w' o' (F.actual u hb) nn aa bb n₁ i')
    (l : Plain F S t i (W.coord w b)) (r : Plain F S u i' (W.coord w' bb))
    (key : Key W w a) (key' : Key W w' aa)
    (pos : (W.coord w b-i:Int)<S.F.N) (sum : (W.coord w b-i:Int)+y=F.zeta t i)
    (pos' : (W.coord w' bb-i':Int)<S.F.N) (sum' : (W.coord w' bb-i':Int)+y=F.zeta u i') :
    Joined F S t u i i' (W.coord w b) (W.coord w' bb) :=
  joined laws last fin h first other l r
    (fun j => iff_of_false (key.clear j) (key'.clear j))
    (plain_land l pos sum) (plain_land r pos' sum')

end
end GSH.Boundary
