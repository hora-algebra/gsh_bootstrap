module

public import GSH.Rejoin.Chosen

@[expose] public section

/-! A terminal start is placed near the observed end. -/
set_option autoImplicit false
namespace GSH.Rejoin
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
open GSH.Survey GSH.Startup
variable {area : Nat} {W : Control R} {w : Word A} {o : Run A → Prior → Y}
    {U : Panel W w T t}
open Dispatch Terminal
variable {J I Z : Type} {a₀ : Beacon.Tables p} {l₀ c₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {γ : Orbit.Lamp A}
    {C₀ : Necklaces.Equipment S D γ.Q} {π : CountClock.Plan J H S.tag}
    {N : CountClock.Machine π I Z c₀} {B : Circuit γ C₀ N} {ρ : CountClock.Pitch π}
    {j₀ u₀ : Int} {E₀ : Terminal.Early γ C₀}
variable {ν : Int} {f : High.Line A} {table : Y → Intervals.Table s S}
variable {c : Sample A M Y s g} {v : Terminal.Survey A}
open Mix.Tiles
open High Mix.Period
variable {C₁ : Wiring.Harness C₀ π} {h₀ h₁ : S.tag} {opt : Option S.tag}
  {β x₁ x₂ : Int} {family : High.Family K.n}

variable {b₀ n₂ : Nat} {ha : WellFormed L t} {P₀ : Pins W}
    {ι : Type}

variable {d₁ i' j' q' r' n' a' b' n₁ k₁ k₂ : Nat}
  {w' : Word A} {o' : Run A → Prior → Y} {hb : WellFormed L u}
  {v' : Terminal.Survey A} {c' : Sample A M Y s g}
  {f' : High.Line A} {x' y' z₁ z₂ β' : Int}
variable {e' : Int} {α α' : Int}


theorem blank {w₀ : M} :
    (S.issued (H:=ι) ⟨none,none,none⟩ f x x' w₀).start=none := by
  cases eq : (S.issued (H:=ι) ⟨none,none,none⟩ f x x' w₀).start with
  | none => rfl
  | some b =>
    obtain ⟨m,k,h⟩ := readOut _ eq
    exact (fallback m k h).elim

def Pointed (F : Almanac T R s C L Y) (B : Circuit γ C₀ N)
    (table : Y → Intervals.Table s S) (ν : Int)
    (t : Tape A M Y g.d) (i : Nat) :=
  (F.steady S (desk F B table ν) t i).start

theorem noStart (ok : F.highOK S t i) (fit : Fits F B) (no : tracks F B t i=none)
    (free : ((desk F B table ν).calls t i).mark=none) :
    Pointed F B table ν t i=none := by
  unfold Pointed
  rw [Assimilation.issued ok, no_detection ok fit no]
  rw [desk_mark] at free
  rw [free]
  exact blank

theorem origin (a₁ : Finding F B t i r q f c)
    (env : Script B t table W o w)
    (free : ((desk F B table ν).calls t i).mark=none)
    {addr : Point s g B.early} (yes : Pointed F B table ν t i=some addr) :
    ∃ v, send B.early c.seed v=addr ∧
      ∃ t₀ out, B.emitted (reply F B t i r c) (F.zeta t i) t₀ out v := by
  unfold Pointed at yes
  rw [Assimilation.issued a₁.atSite,a₁.start env free] at yes
  exact emission yes

theorem shortRange {v₀ : TPoint B.Ys} {out : Out p M V}
    (fromChoice : B.emitted v x h₀ out v₀) :
    v.later=true ∧ -300*B.Ys≤Terminal.relative v₀ ∧ Terminal.relative v₀≤300*B.Ys ∧
      (γ.Q<v.q → -2*B.Ys≤Terminal.relative v₀) := by
  have := B.wide;have := B.size
  rcases fromChoice with ⟨_,_,_,a,_⟩ | ⟨s₀,_,d,_,_,k,_,e⟩
  · obtain ⟨l,r,_⟩ := a.1.position
    exact ⟨a.1.live,by omega,by omega,fun _ => by omega⟩
  · have := k.ticket.2.1;have := k.ticket.2.2.1;have := s₀.small
    exact ⟨k.live,by omega,by omega,fun _ => by omega⟩

theorem earlyCut (a₁ : Finding F B t i r q f c) (size : Stage F B W)
    (a₂ : Facing F B t i j h₀ β y e)
    (long : (j:Int)+4*B.Ys≤r)
    (near : e=0 ∨ γ.Q<q ∨ (j:Int)+300*B.Ys≤r)
    {v₀ : TPoint B.Ys} {out : Out p M V}
    (fromChoice : B.emitted (reply F B t i r c) (F.zeta t i) h₁ out v₀) :
    (j:Int)≤r+Terminal.relative v₀ := by
  obtain ⟨yes,l,_,spec⟩ := shortRange fromChoice
  have n := B.size
  rcases near with eq|big|late
  · have := a₁.later.mp yes
    have := a₂.width
    have := size.step
    have := size.lag
    have : i≤(F.chart t).scalar i := (F.P.range _ _ i).1
    have := a₂.cut
    rw [eq,Int.zero_mul] at this
    omega
  · have count : (reply F B t i r c).q=q := a₁.shared.count
    have := spec (by omega)
    omega
  · omega

end
end GSH.Rejoin
