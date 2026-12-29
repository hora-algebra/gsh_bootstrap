module

public import GSH.Avoider.Offer

@[expose] public section

/-!
A right-hand trial sees a single bounded prefix at the beginning
of its own factor. Coordinate H is the cut. The first site is a
dummy at zero, with the alleged time and tuple. All remaining
sites lie at least R letters after the cut.
-/
set_option autoImplicit false
namespace GSH.Avoider
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale} {A : Lang α} {D : Reader α M V}
  {T : Action α M V} {w u v : Word α} {c p q θ : Nat} {s : Signal M V}

def window (d : Scale) (w : Word α) := w.take (1000*d.L)

theorem window_length (enough : 1000*d.L≤w.length) :
    (window d w).length=1000*d.L := by
  unfold window
  rw [List.length_take,Nat.min_eq_left enough]

theorem window_append (enough : 1000*d.L≤u.length) :
    window d (u++v)=window d u := List.take_append_of_le_length enough

theorem window_take (bound : 1000*d.L≤q) :
    window d (w.take q)=window d w := by
  unfold window
  rw [List.take_take,Nat.min_eq_left bound]

theorem Scale.localData (d : Scale) :
    0<d.H ∧ d.H<d.g ∧ d.g≤d.R ∧ d.H+d.R<d.gap ∧ 10*d.gap<d.L/10 ∧
      0<d.L ∧ d.H+d.R<d.G := by
  have := d.reserve
  have := d.scale
  have := d.positive
  have := show d.G=1000000*d.R from rfl
  omega

namespace Reader
def synthetic (D : Reader α M V) (T : Action α M V) (d : Scale)
    (w : Word α) (θ : Nat) (s : Signal M V) : Chart d M V where
  site p := p=0 ∨ (d.H+d.R≤p ∧ (D.line T d w).site (p-d.H))
  theta p := if p=0 then θ else D.theta d w (p-d.H)+d.H
  signal p := if p=0 then s else D.sig d w (p-d.H)
  product i j := T.prod (part w (i-d.H) (j-d.H))

theorem ghost : (D.synthetic T d w θ s).site 0 := Or.inl rfl

theorem ghost_tick : (D.synthetic T d w θ s).theta 0=θ := rfl
theorem ghost_sig : (D.synthetic T d w θ s).signal 0=s := rfl

theorem visible (time : d.H+d.R≤p) :
    (D.synthetic T d w θ s).site p ↔ (D.line T d w).site (p-d.H) := by
  have := d.localData
  constructor
  · rintro (h|h)
    · omega
    exact h.2
  exact fun h => Or.inr ⟨time,h⟩

theorem sees (time : d.H+d.R≤p) :
    (D.synthetic T d w θ s).theta p=D.theta d w (p-d.H)+d.H ∧
    (D.synthetic T d w θ s).signal p=D.sig d w (p-d.H) := by
  have := d.localData
  exact ⟨ite_eq_right (by omega),ite_eq_right (by omega)⟩

theorem insert (past : d.R≤p) :
    (D.synthetic T d w θ s).site (p+d.H) ↔ (D.line T d w).site p := by
  rw [visible (by omega),Nat.add_sub_cancel]

theorem armWindow (D : Reader α M V) (d : Scale) (w : Word α) (c : Nat)
    (h : Claim M V) (θ : Nat) (S : Signal M V → Prop) :
    D.arm d (window d (w.drop c)) 0 h θ S ↔ D.arm d w c h θ S := by
  have := d.localData
  unfold arm window
  rw [List.drop_zero,List.take_take,Nat.min_eq_left (by omega)]
end Reader

namespace Inputs
variable (inp : Inputs A T d D)
include inp

theorem denser (hw : A w) (i : Nat) :
    ∃ p, (D.line T d w).site p ∧ i≤p ∧ p≤i+2*d.gap := by
  by_cases early : i+d.gap≤w.length
  · obtain ⟨p,site,lo,hi⟩ := inp.dense _ hw _ early
    exact ⟨p,Or.inl site,lo,by omega⟩
  obtain ⟨p,site,lo,hi⟩ := Reader.artificial d w.length i (by omega)
  exact ⟨p,Or.inr site,lo,hi⟩

theorem receiver (hw : A w) (time : θ≤2*d.H) (s : Signal M V) :
    (D.synthetic T d w θ s).Valid := by
  have ok := inp.valid hw
  have := d.localData
  constructor
  · rintro i j (a|⟨lo,a⟩) (b|⟨hi,b⟩) lt
    · omega
    · omega
    · omega
    have := ok.spaced _ _ a b (by omega)
    omega
  · intro i
    obtain ⟨p,site,lo,hi⟩ := inp.denser hw (max d.R (i-d.H))
    exact ⟨p+d.H,(Reader.insert (by omega)).mpr site,by omega,by omega⟩
  · rintro p (rfl|⟨low,site⟩)
    · rw [Reader.ghost_tick]
      omega
    rw [(Reader.sees low).1]
    have := inp.bound ((w.drop (p-d.H)).take (3*d.gap))
    unfold Reader.theta
    omega

theorem initialLink (her : Hereditary A) (hw : A w) (site : D.site d w p)
    (room : p+4*d.gap≤w.length) :
    Chart.Link (D.line T d (w.take p)) (D.line T d w) 0 0 0 p := by
  have known := site.1
  refine ⟨inp.valid (her.take hw p),inp.valid hw,Nat.le_refl _,
    (Reader.lineTake (Nat.le_refl _) known).mpr (.inl site),?_,?_,?_,?_⟩
  · exact fun _ _ h => Reader.lineTake h known
  · intro x _ early old
    have tr := (Reader.lineTake (Nat.le_of_lt early) known).mp old
    exact (inp.settled _ hw _ _ (Reader.head tr (by omega)) site early (by omega)).1.symm
  · intro x _ early old
    have tr := (Reader.lineTake (Nat.le_of_lt early) known).mp old
    exact (inp.settled _ hw _ _ (Reader.head tr (by omega)) site early (by omega)).2.symm
  exact fun _ _ _ _ h => congrArg T.prod (part.take _ h)
end Inputs
end
end GSH.Avoider
