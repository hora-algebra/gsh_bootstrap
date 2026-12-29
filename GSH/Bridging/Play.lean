module

public import GSH.Bridging.Playing
public import GSH.Mixed.MirrorWaiting

@[expose] public section

set_option autoImplicit false
namespace GSH.Bridging
open GSH.Delivery
open GSH.Startup GSH.Rejoin GSH.Return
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
open GSH.Survey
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
variable {window origin : Nat} {proof : WellFormed L t} {G : Run A}
    {later₀ : Int} {P₀ : Pins W}

variable {family : High.Family K.n} {tag : S.tag} {lamp₀ : Orbit.Factors γ}
  {D₀ : Dispatch.Clock D lamp₀} {C₁ : Wiring.Harness C₀ π}
  {C₂ : Type} {cmd : Station.Calls p M V C₂ K.n} {J₀ : Instructions D M V}
  {display : Int → Prop} {screen : Grid} {sample : Option (Terminal.Survey A)}

open Incidence
variable {Aux : Type}
    {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ : Program A M V D b Aux g.d} {o₀ : Run A → Prior → Record D M V b Aux}
    {p₀ : WellFormed L t₀} {span₀ : Nat → Prop} {name : Dispatch.Call p M V}
    {slot : Fin l₀} {z₀ k₀ : Int} {role : Physical.Role K.n} {assign : S.tag → Int → Int → Z}

variable {anchors : Dispatch.Lists p} {miss : Nat → Prop} {turn : Bool}
    {target costs slack : Nat} {Q : Fin l₀ → Int → Prop} {bit₀ : Bool}

variable {len₀ : Nat} {Q₀ : Type} {path : Path (F₀.line t₀)}
    {book : GSH.Control.Book Q₀} {post : Option Nat} {intervals : Intervals len₀}
    {input output : V} {action : HAction p M V}
    {asks : Dispatch.Call p M V → Fin l₀ → Int → Prop}


variable {X : Type} {μ : Inscription.Labels C₀ X} {ξ : X} {h₀ : S.tag}
    {table₀ : Record D M V b Aux → GSH.Intervals.Table s S}
    {seat : Seated W F₀ B} {a' b' i' j' : Nat}
open Assimilation

open Rightward HighPair GSH.Sites
variable {w' w'' rawTail rawPad : Word A} {o' o'' : Run A → Prior → Record D M V b Aux}
   {u' u'' : Program A M V D b Aux g.d} {θ : Nat} {raw : Trial.Cut A}
   {l r' : Nat} {p' : WellFormed L u'}

variable {angle : a₀.Point} {μ₁ : Inscription.Labels C₀ (X × a₀.Point)}

variable {h₁ : S.tag}


open GSH.Fixture
variable {e₁ : Fixture.Line C₀ lamp₀} {k₁ : Fixture.First e₁} {r₁ : Fixture.Level k₁}
    {N₁ : r₁.System Z c₀} {defs : Fixture.Defaults D M V}
variable {b₀ : Nat}

open Boundary Meetings
variable {Z₀ : Panel W w T t₀} {Z₁ : Panel W w' T u'}
    {d₀ : PortRef A M V D b Aux g.d} {a₁ : A}

variable {encode : Vetting.Page a₀ b → Z} {decode : Z → Vetting.Page a₀ b}
    {ν₀ : Int} {ξ' : X}
open Settling

variable {q' q₁ : Nat} {post' : Option Nat} {F₁ : Seated W F₀ (r₁.circuit N₁)}


open GSH.Endorse GSH.Mixed.Cold.PortPack
open Bidding Journal Hot Beacon
variable {J₁ : Dispatching F₀} {E₁ : Ledger F₀}
    {log log₁ : Journal A M (Record D M V b Aux) g.d}
    {σ τ : RegisterState A M V D b Aux g.d}
    {hist hist' : Replacement p} {u₀' : Program A M V D b Aux g.d}
    {p'' : WellFormed L u''} {l₁ r₀ r₃ q₂ len₁ X₀ cost : Nat}
    {size : PortPack.Sized E₁ (l₁+3)}
    {prompt : F₀.Prompt S (desk F₀ B table₀ ν)}
    {msg : HName p} {age : Mandate p M V}
variable {w₂ : Word A} {o₂ : Run A → Prior → Record D M V b Aux}
    {t₂ : Program A M V D b Aux g.d} {window' origin' : Nat}
    {p₂ : WellFormed L t₂} {prompt₁ : F₀.Prompt S (desk F₀ (r₁.circuit N₁) table₀ ν)}
    {cover : Nat}

open Relocation
variable {i₁ i₂ m fore aft fore₀ aft₀ n₀ m₀ : Nat} {δ₁ δ₂ : Int}
    {uₐ uₑ t₃ t₄ t₅ : Program A M V D b Aux g.d}
    {pa : WellFormed L uₐ} {pe : WellFormed L uₑ} {post₁ post₂ : Option Nat}
open Dossier
variable {base : Nat} {v₀ v₁ v₂ v₃ : Program A M V D b Aux g.d} {ℓ ℓ' : Nat}
    {Θ η : Nat}

set_option maxHeartbeats 1350000 in
theorem play (here : Located J₁ E₁ log i σ log₁ v₀)
    (valid : Entire J₁ E₁ log)
    (op : Operative J₁ E₁) (reserve : Reserves J₁)
    (spare : Θ+(E₁.times.near+E₁.times.delay)≤p.L.k)
    (safe : ¬Fire J₁ E₁ log Θ η (block (F₀.changed log) i))
    (visit : Attend (F₀.changed log) i)
    (seg : Segment L (v₂++v₁)) (cut : Canonical v₂) (len : headAt v₂=i)
    (same : Smooth R.letter (erase log) (v₂++v₁) i)
    (later : i<F₀.stop (v₂++v₁)) :
    ∃ τ v₃, Playing J₁ E₁ (erase log) σ.start.past σ.first i Θ τ v₃ v₁ ∧
      erase (τ.script (v₃++v₁))=v₂++v₁ ∧
      Waiting J₁ E₁ v₂ v₁ τ v₃ ∧
      Mirror J₁ E₁ σ (v₀++rest log i) τ (v₃++v₁) i ∧
      (rest log i≠[] → v₁≠[] → SameRead J₁ E₁ (prior log i) v₂) := by
  have len₀ : headAt (prior log i)=i := head_index_of_le here.in_text
  have cut₀ : Canonical (prior log i) := (FirstGap.valid here.in_text).2
  obtain ⟨τ,v₃,h,mir,e⟩ := here.waiting.smooth op seg cut₀ cut (by rw [prior_rest,len₀];exact same)
    (len₀.trans len.symm) (by rw [prior_rest,len₀];exact visit.alive) (by rw [len];exact later)
  rw [len₀] at mir
  have text : erase (τ.script (v₃++v₁))=v₂++v₁ := by
    rw [Dossier.script,attach,erase_add,returns,←List.append_assoc,h.place]
  have gap : FirstGap (v₃++v₁) v₃.length :=
    (FirstGap.split ..).mpr (mir.target.canonical.add.mp (by rw [h.place];exact cut))
  have pos : τ.position (v₃++v₁) v₃.length=i := by
    rw [←h.place,head_advance,erase_head] at len
    rw [Dossier.position,Journal.cut,len]
  have win := here.smooth_window mir op reserve spare safe
  obtain ⟨_,_,r,pre,owed⟩ := here.regular valid visit safe
  exact ⟨τ,v₃,⟨h.arrived,by rw [←mir.start],mir.base.symm,by rw [text];exact same,gap,pos,
    (mir.same.same_visit (Nat.le_refl _)).mp (here.present visit),win,
    win.pending pos h.quiet,r,pre,mir.same.unpaid here.after pre owed⟩,
    text,h,mir,e⟩


end
end GSH.Bridging
