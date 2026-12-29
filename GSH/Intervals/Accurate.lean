module

public import GSH.Intervals.Erase

@[expose] public section

/-! Correctness of the single-source arithmetic readings
on every marked query on an actual tape. -/
set_option autoImplicit false
namespace GSH.Intervals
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
open Survey
variable {area : Nat} {W : Control R} {w : Word A} {o : Run A → Prior → Y}
    {U : Panel W w T t}
open Dispatch Terminal
variable {J I Z : Type} {a₀ : Beacon.Tables p} {l₀ c₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {γ : Orbit.Lamp A}
    {C₀ : Necklaces.Equipment S D γ.Q} {π : CountClock.Plan J H S.tag}
    {N : CountClock.Machine π I Z c₀} {B : Circuit γ C₀ N} {ρ : CountClock.Pitch π}
    {j₀ u₀ : Int} {E₀ : Terminal.Early γ C₀}
variable {table : Y → Table s S} {value₀ : Y × Int}

def Saved (B : Circuit γ C₀ N) (R : Raw A g)
    (o : Run A → Prior → Y) (table : Y → Table s S) :=
  ∀ (f : Run A) (u : Prior) (j : CountClock.Pitch π), f.q=j.q →
    table (o f u)=put s B j (f.count R)

theorem accurate
    (multiple : N.s.period∣(g.period:Int))
    (saved : Saved B R o table)
    (text : t=W.project w T o) (near : b≤s.R)
    (lo : 0≤x) (hi : x≤s.g)
    (found : (reading F (zone s)).value b q t i r=some value₀)
    (eq : (q:Int)=ρ.q) :
    ask s table x (some value₀)=B.record ρ (r-(i+x:Int)) := by
  obtain ⟨v,y⟩ := value₀
  obtain ⟨U,⟨a,b₀,at₀⟩,period,p,h,m,n,len,rfl,rfl⟩ := actual text found
  have pitch : (U.frame.q.val:Int)=ρ.q := by rw [period,eq]
  have t₀ : (U.run.q:Int)=ρ.q := by
    have e : U.frame.q.val=U.run.q := U.ok.frame_q
    rwa [e] at pitch
  rw [ask,at₀.recorded,saved U.run U.prior ρ t₀,consult_put]
  · exact record B ρ pitch multiple r i x
  have f := U.geometry
  have := F.space.large
  have := F.space.room
  have := F.space.align
  unfold zone at p
  omega

theorem answered
    (multiple : N.s.period∣(g.period:Int))
    (saved : Saved B R o table)
    (text : t=W.project w T o) (near : b≤s.R)
    (found : (reading F (zone s)).value b q t i r≠none)
    (eq : (q:Int)=ρ.q) :
    ask s table (F.zeta t i) ((reading F (zone s)).value b q t i r)=
      B.record ρ (r-(F.chart t).scalar i:Int) := by
  cases h : (reading F (zone s)).value b q t i r with
  | none => exact (found h).elim
  | some t₀ =>
    have e : i≤(F.chart t).scalar i ∧ (F.chart t).scalar i<i+s.g := F.P.range _ _ i
    have y := accurate multiple saved text near (x:=F.zeta t i)
      (by omega) (by unfold Almanac.zeta;omega) h eq
    rwa [show (i:Int)+F.zeta t i=(F.chart t).scalar i by unfold Almanac.zeta;omega] at y

end
end GSH.Intervals
