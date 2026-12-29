module

public import GSH.High.Move

@[expose] public section

/-!
The site and tile parameters are chosen before the exponent.
Signal lists are taken on padded suffixes. The padding is irrelevant
at a query protected by a later reset in the unpadded part.
-/

set_option autoImplicit false
namespace GSH.High
open GSH.Mix.Period GSH.Mix.Keys GSH.Avoider GSH.Mix.Runs GSH.Mix.Tiles

variable {A : Type} {P j z x : Int} {m : Nat} {f h : Line A}

structure Clock (A : Type) (P : Int) extends Thin A where
  a : A
  positive : 0<P
  room : 10000*P<g
  prog : Program P (10000000*P)
  wait_eq : prog.delay=50*P
  short : prog.lead≤b

namespace Clock
variable (b : Clock A P)

theorem make (a : A) (enum : Listed A) (pos : 0<P) :
    Nonempty (Clock A P) := by
  let u := 10^8*((10000*P+1)^3)
  let v := max 1 (max u (10000*P))
  have big : u≤v := by unfold v;omega
  have vp : 0<v := by unfold v;omega
  have gsize : 10000*P < 1001*(100*v+1) := by unfold v;omega
  obtain ⟨S,eq,gg⟩ := Thin.make enum vp
    (show 1000*(100*v+1)<1001*(100*v+1) by omega)
  exact ⟨⟨S,a,pos,by omega,
    Program.large pos (Int.le_refl _) big (show v≤33*(v/3) by
      have : 10000*P≤v := by unfold v;omega
      omega),rfl,by change v/3≤S.b;omega⟩⟩

def scale (m : Nat) : Scale where
  H := (10*P).toNat
  g := b.g.toNat
  gap := (b.gap m).toNat
  positive := by have := b.positive;omega
  width := by have := b.positive;have := b.room;omega
  enough := by
    have := b.gp
    have h := (b.gap_size m).2.1
    unfold Thin.R at h
    omega

theorem sizes (m : Nat) : ((b.scale m).H:Int)=10*P ∧
    ((b.scale m).g:Int)=b.g ∧ ((b.scale m).gap:Int)=b.gap m ∧
    (b.scale m).R=b.R.toNat := by
  have := b.positive
  have := b.gp
  have := (b.gap_size m).2.2
  simp only [scale,Scale.R,Thin.R]
  omega

open Classical in
noncomputable def signals (m : Nat) (f : Line A) : List Int :=
  ((List.range (3*b.gap m+1).toNat).map (fun n : Nat => (n : Int))).filter
    (fun i => decide (b.Z.future f i))

theorem mem (m : Nat) (f : Line A) (z : Int) :
    z ∈ b.signals m f ↔ 0≤z ∧ z≤3*b.gap m ∧ b.Z.future f z := by
  simp only [signals,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨n,lo,rfl⟩,hit⟩
    exact ⟨by omega,by omega,hit⟩
  · rintro ⟨lo,hi,hit⟩
    exact ⟨⟨z.toNat,by omega,by omega⟩,hit⟩

theorem sorted (m : Nat) (f : Line A) : (b.signals m f).Pairwise (· < ·) := by
  apply List.Pairwise.filter
  apply List.pairwise_map.mpr
  exact List.pairwise_lt_range.imp (by intros;omega)

theorem apart {y : Int} (hi : z∈b.signals m f) (lo : y∈b.signals m f) (before : y<z) :
    y-b.prog.delay<z-b.prog.lead := by
  have := b.Z.fwd_space f y z ((b.mem _ _ _).mp lo).2.2 ((b.mem _ _ _).mp hi).2.2 before
  have := b.short
  have := b.wait_eq
  have := b.positive
  omega


noncomputable def grid (m : Nat) (f : Line A) := b.prog.run 0 (b.signals m f)
theorem valid (m : Nat) (f : Line A) : Valid P (10000000*P) (b.grid m f) :=
  b.prog.run_ok _ _

theorem transfer (low : 0≤j) (near : -P≤x ∧ x≤0)
    (inward : b.g≤2*z) (high : z+j≤3*b.gap m)
    (reset : b.Z.future f z) (same : Same 0 (z+61*b.b) f (shift h j)) :
    b.grid m h (x+j)=(b.grid m f x).move j := by
  have := b.width
  have := b.wait_eq
  have := b.short
  have := b.room
  have := b.positive
  have := b.pos
  have agree : ∀ v, 0≤v → v≤z → (b.Z.future f v ↔ b.Z.future h (v+j)) := by
    intro v a l
    have cond : Aligned f h 0 j 0 (z+61*b.b) := by
      intro i lo hi
      simpa only [shift,Int.zero_add] using same i lo hi
    have e := future_eq b.Z b.pos cond a (by omega)
    rwa [Int.zero_add,Int.add_comm j] at e
  have atZ := (b.mem m f z).mpr ⟨by omega,by omega,reset⟩
  have atZ' := (b.mem m h (z+j)).mpr ⟨by omega,high,(agree _ (by omega) (by omega)).mp reset⟩
  apply run_cmp b.prog (by omega) (by omega) (b.sorted m f) (b.sorted m h) atZ atZ'
    (fun _ h e => b.apart atZ h e) (fun _ h e => b.apart atZ' h e)
  intro v lo hi
  rw [b.mem,b.mem,agree v (by omega) (by omega)]
  exact ⟨fun k => ⟨by omega,by omega,k.2.2⟩, fun k => ⟨by omega,by omega,k.2.2⟩⟩


def view (m : Nat) (w : Word A) (p : Nat) :=
  line b.a ((w.drop p).take (3*(b.scale m).gap))

variable {w : Word A} {p c q : Nat}

theorem at_view (m : Nat) (w : Word A) (p : Nat) :
    Same 0 (3*b.gap m) (b.view m w p) (shift (line b.a w) p) := by
  have s := b.sizes m
  exact fun i lo hi => window _ p _ i lo (by omega)

theorem at_mark (hit : b.Z.future (line b.a w) z)
    (lo : (p:Int)≤z) (hi : z+61*b.b≤p+3*b.gap m) :
    b.Z.future (b.view m w p) (z-p) := by
  have cond : Aligned (b.view m w p) (line b.a w) 0 p 0 (3*b.gap m) := by
    intro i l h
    simpa only [shift,Int.zero_add] using b.at_view m w p i l h
  have e := future_eq b.Z b.pos cond (show 0≤z-p by omega) (by omega)
  rw [Int.zero_add,show (p:Int)+(z-p)=z by omega] at e
  exact e.mpr hit

theorem align_view (w : Word A) (m : Nat) (pc : p≤c) :
    Same 0 (3*b.gap m-(c-p : Int)) (b.view m w c) (shift (b.view m w p) (c-p)) := by
  intro i lo hi
  have s := b.at_view m w c i lo (by omega)
  have t := b.at_view m w p ((c:Int)-p+i) (by omega) (by omega)
  unfold shift at *
  rw [show (p:Int)+((c:Int)-p+i)=c+i by omega] at t
  exact s.trans t.symm

theorem visibility (ok : b.High m (line b.a w) 0 w.length)
    (good : p+4*(b.scale m).gap≤w.length)
    (pc : p≤c) (ch : c≤p+(b.scale m).H) (near : -P≤x ∧ x≤0) :
    b.grid m (b.view m w p) (x+((c:Int)-p)) =
      (b.grid m (b.view m w c) x).move ((c:Int)-p) := by
  have sz := b.sizes m
  have := b.room
  have := b.width
  have := b.pos
  have gap := b.gap_size m
  obtain ⟨z,zl,zr,hit⟩ := (b.interval ok (x:=(p:Int)+b.gap m)
    (by omega) (by omega)).1
  unfold Thin.R at *
  have signal := b.at_mark (m:=m) (p:=c) hit (by omega) (by omega)
  exact b.transfer (by omega) near (by omega) (by omega) signal
    (fun i lo hi => b.align_view w m pc i lo (by omega))

theorem earlier (w : Word A) (m : Nat) (p q : Nat) (valid : q≤w.length) :
    Same 0 (q-p : Int) (b.view m w p) (b.view m (w.take q) p) := by
  intro i lo hi
  by_cases late : p+3*(b.scale m).gap≤q
  · unfold view
    rw [List.drop_take,List.take_take,Nat.min_eq_left (by omega)]
  have := b.sizes m
  have b₀ := b.at_view m w p i lo (by omega)
  have b₁ := b.at_view m (w.take q) p i lo (by omega)
  rw [b₀,b₁]
  exact (take_line valid (a:=b.a) ((p:Int)+i) (by omega) (by omega)).symm

theorem settled (m : Nat) (valid : q≤w.length) (sep : (p:Int)+b.g≤q)
    (post : b.B (line b.a w) q) :
    b.grid m (b.view m w p) 0=b.grid m (b.view m (w.take q) p) 0 := by
  by_cases late : p+3*(b.scale m).gap≤q
  · unfold view
    rw [List.drop_take,List.take_take,Nat.min_eq_left (by omega)]
  have := b.sizes m
  have := b.width
  have := b.pos
  have := b.positive
  have hit : b.Z.future (line b.a w) (q-b.lag) := b.active post
  unfold Thin.lag at hit
  have signal := b.at_mark (m:=m) (p:=p) hit (by omega) (by omega)
  have eq := b.transfer (Int.le_refl 0) (x:=0) ⟨by omega,by omega⟩
    (m:=m) (by omega) (by omega) signal (h:=b.view m (w.take q) p)
    (by
      intro i lo hi
      simpa only [shift,Int.zero_add] using b.earlier w m p q valid i lo (by omega))
  simpa [Tile.move] using eq.symm
end Clock
end GSH.High

