module

public import GSH.Dispatch.Plans

@[expose] public section

/-!
The case of the paying installed V in §24.3 supplies the
accessible post at its actual cache age for every start rank,
including when the original path had general payments.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec Recall
open scoped Classical
noncomputable section
variable {I M V : Type} {A : Line} {p : Param} {P : Path A} {B : Control.Book I}
  {q i j a t x k s δ g h : Nat} {C : Beacon.Catalog p} {U : Beacon.Tables p}

structure Window (A : Line) (δ x a : Nat) : Prop where
  later : x≤a
  near : A.clock δ a ≤ A.clock δ x + 200*δ

def restore (p : Param) (P : Path A) (j q s n : Nat) :=
  ∃ (k : Nat) (site : A.site s) (live : A.chart.step s n < A.bound),
    0<k ∧ n=k+(q-j) ∧
    Path.Aligned P (Path.fresh A s n site live) s j q k n ∧
    (Path.fresh A s n site live).Witness p.L.R p.L.d k n ∧
    (∀ age, age ≤ p.L.R → P.recent q age=(Path.fresh A s n site live).recent n age)

def directs (P : Path A) (δ q s : Nat) (post : Option Nat) (o : HName p) :=
  o.applies A δ s (P.time q) ∧
    match post with
    | none => o.rank.isSome=true
    | some j => o.rank=none ∧ restore p P j q s o.count

abbrev optionsOK (P : Path A) (δ q a : Nat) (post : Option Nat)
    (fields : Rank p → HName p) :=
  ∀ s, A.Visible δ a s → directs P δ q s post (fields (key p A δ a s))

theorem appointments (bounds : Ranks p δ g) (metric : A.Measured δ g)
    (wide : p.L.d+100≤p.L.H) (band : P.InBand δ p.L.H i q) (inside : q≤P.last)
    (start : Window A δ (P.time i) a) (post : Option Nat)
    (access : ∀ j, post=some j → P.Witness p.L.R p.L.d j q) :
    ∃ fields : Rank p → HName p, optionsOK P δ q a post fields := by
  cases post with
  | none =>
    obtain ⟨fields,ok⟩ := high_general bounds metric (by omega) start.later start.near
      (P.live _ inside) band.1 band.2 (P.atSite _ inside)
    exact ⟨fields,fun s h => ⟨(ok s h).2,(ok s h).1⟩⟩
  | some j =>
    apply options bounds metric (fun s o => directs P δ q s (some j) o)
    intro s seen
    have cl : A.clock δ s≤P.cost δ i+500*δ := by
      have := seen.close
      have := start.near
      unfold Path.cost
      omega
    obtain ⟨n,k,live,pk,time,fresh,cap,aligned,wit,same⟩ :=
      Path.orbit_release metric (access j rfl) wide band
        (Nat.le_trans start.later seen.after) seen.valid cl
    refine ⟨⟨⟨n,by omega⟩,none⟩,⟨fresh,P.live _ inside,seen.valid,aligned.finish.symm⟩,
      rfl,_,seen.valid,live,pk,time,aligned,wit,same⟩

theorem resolves {post : Option Nat} {fields : Rank p → HName p}
    (ok : optionsOK P δ q a post fields) (seen : A.Visible δ a s)
    (hit : Pay.Goal.points A δ s False x (fields (key p A δ a s)).goal) :
    x=P.time q :=
  Pay.Goal.unique hit (ok _ seen).1.2

end
end GSH.Dispatch
