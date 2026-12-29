module

public import GSH.Rejoin.Reserve

@[expose] public section

/-! In an unshifted short-power agreement the short period carried
by an arbitrary left arm can be recognized in the actual right tape. -/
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


variable {G : Board K H Y g.d} {φ : H → H} {goal : Call p M V}

open Assimilation
variable {veto : Int → Prop} {key key' : P.J}
variable {mc mc' : Int}


open Necklaces

structure Flag (C₀ : Necklaces.Equipment S D γ.Q) (R : Raw A g)
    (t : Tape A M Y g.d) (i j : Nat) (h₀ : S.tag) : Prop where
  given : ∃ q f, Declares C₀ R t i j q f h₀ ∧ ∃ short : Short γ.Q q f,
    (own C₀ h₀).atPhase short.typeOf (short.phase j)

theorem Flag.read (a : Flag C₀ R t i j h₀)
    (s₀ : Short γ.Q q f) (stamp : (own C₀ h₀).atPhase s₀.typeOf (s₀.phase j)) :
    Declares C₀ R t i j q f h₀ := by
  obtain ⟨q',f',claim,s₁,ask⟩ := a.given
  have eq : s₁.entry j=s₀.entry j := Option.some.inj (ask.symm.trans stamp)
  have sz := s₁.size s₀ (congrArg Prod.fst eq)
  have sh := s₁.exact s₀ eq
  have a : q'=q := by omega
  have b : f'=f := by
    funext x
    have h := congrFun sh (x-j)
    rwa [shift,shift,show (j:Int)+(x-j)=x by omega] at h
  subst q';subst f'
  exact claim

theorem entry {q : Int} (s₀ : Short γ.Q q f) (s₁ : Short γ.Q q f')
    (same : shift f j=shift f' j') :
    s₀.entry j=s₁.entry j' := by
  have h : (⟨_,s₀.shifted j⟩ : { z : High.Line A // Short γ.Q q z })=
      ⟨_,s₁.shifted j'⟩ := Subtype.ext same
  have eq : (s₀.shifted j).entry 0=(s₁.shifted j').entry 0 :=
    congrArg (fun z : { z : High.Line A // Short γ.Q q z } => z.2.entry 0) h
  rw [s₀.static,s₁.static,Int.add_zero,Int.add_zero] at eq
  exact eq

theorem Joint.phaseAt
    (h : Joint F B t u i i' j j' q r r' f f' c c' h₀ β β' y e e') :
    shift f j=shift f' j' := by
  funext x
  have v := congrFun h.phase ((j:Int)+x-r)
  have := h.last
  unfold shift at *
  rwa [show (r:Int)+(j+x-r)=j+x by omega,show (r':Int)+(j+x-r)=j'+x by omega] at v

theorem Joint.flag
    (h : Joint F B t u i i' j j' q r r' f f' c c' h₀ β β' y e e')
    (a : Flag C₀ R u i' j' h₀)
    (s₀ : Short γ.Q q f) (stamp : (own C₀ h₀).atPhase s₀.typeOf (s₀.phase j)) :
    Declares C₀ R u i' j' q f' h₀ := by
  have s₁ : Short γ.Q q f' := ⟨h.second.hit.run.run.least,s₀.small⟩
  have k := entry s₀ s₁ h.phaseAt
  exact a.read s₁ (stamp.trans (congrArg some k))

end
end GSH.Rejoin
