import GSH.High.Cuts

/-! Restriction of the line tests to actual finite windows. -/
set_option autoImplicit false
namespace GSH.High
open GSH.Avoider GSH.Scan GSH.Mix.Keys GSH.Mix.Runs GSH.Mix.Period
open GSH.Mix

variable {A M V : Type} {n k i j : Nat} {τ u v x y a t r : Int} {p q : Tier}
    {s z : Step} {F : Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}
variable {D : Type} {m : Nat} {T : Action A M V} {j₀ : Family n}

open GSH.Mix.Tiles

namespace Core
variable (K : Core T D n m τ k) (C : Clock A K.J.N) (d : Nat)

noncomputable def reader : Reader A M V where
  past := C.past C.a
  delay := fun l => ((C.grid d (line C.a l) 0).finish K.J.N).toNat
  output := fun l => K.evaluate (line C.a l) (C.grid d (line C.a l))
  left := K.left
  right := fun l => K.right (line C.a l) (C.grid d (line C.a l))

variable {l : Word A} {i j c : Nat}

theorem site_iff :
    (K.reader C d).site (C.scale d) l i ↔
      i≤l.length ∧ C.R≤i ∧ C.B (line C.a l) i := by
  unfold Reader.site
  rw [(C.sizes d).2.2.2]
  apply and_congr_right
  intro le
  exact C.site_past _ _ le

theorem space (s : (K.reader C d).site (C.scale d) l i)
    (v : (K.reader C d).site (C.scale d) l j) (lt : i<j) : i+(C.scale d).g≤j := by
  have a := ((K.site_iff C d).mp s).2.2
  have b := ((K.site_iff C d).mp v).2.2
  have := C.spaced a b (by omega)
  have := C.sizes d
  omega

def Safe (l : Word A) := C.High d (line C.a l) 0 l.length

theorem dense (safe : K.Safe C d l) (le : i+(C.scale d).gap≤l.length) :
    ∃ p, (K.reader C d).site (C.scale d) l p ∧ i≤p ∧ p≤i+(C.scale d).gap := by
  have := C.sizes d
  have := C.gp
  obtain ⟨p,lo,hi,hit⟩ :=
    (C.interval safe (x:=i) (by omega) (by omega)).2
  have rp : 0<C.R := by unfold Thin.R;omega
  refine ⟨p.toNat,(K.site_iff C d).mpr ⟨by omega,by omega,?_⟩,by omega,by omega⟩
  rwa [Int.toNat_of_nonneg (show 0≤p by omega)]

theorem gap : 100000*K.J.N < C.gap d := by
  have := C.room
  have := C.positive
  have h := (C.gap_size d).2.1
  unfold Thin.R at h
  omega

theorem bound (l : Word A) : (K.reader C d).delay l≤(C.scale d).H := by
  have := C.sizes d
  have := scalar_bounds (C.valid d (line C.a l))
  simp only [reader]
  omega

theorem settled (s : (K.reader C d).site (C.scale d) l i)
    (v : (K.reader C d).site (C.scale d) l j) (lt : i<j) :
    (K.reader C d).theta (C.scale d) l i=(K.reader C d).theta (C.scale d) (l.take j) i ∧
    (K.reader C d).sig (C.scale d) l i=(K.reader C d).sig (C.scale d) (l.take j) i := by
  have sz := C.sizes d
  have := K.space C d s v lt
  have := C.room
  have good := (K.site_iff C d).mp v
  have eq := C.settled d (p:=i) good.1 (by omega) good.2.2
  constructor
  · change i+((C.grid d (C.view d l i) 0).finish K.J.N).toNat =
      i+((C.grid d (C.view d (l.take j) i) 0).finish K.J.N).toNat
    rw [eq]
  · exact K.evalFixed (C.valid _ _) (fun j' lo hi =>
        C.earlier l d i j good.1 j' lo (by omega)) eq


theorem in_view (le : i≤j) (hi : j≤l.length) (span : (j:Int)-i≤30*K.J.N) :
    cut (C.view d l i) 0 (j-i:Int)=part l i j := by
  have := K.gap C d
  have := C.positive
  rw [cut_sub (C.at_view d l i) (Int.le_refl _) (show (j:Int)-i≤3*C.gap d by omega),
    cut_shift,Int.add_zero,show (i:Int)+(j-i)=j by omega]
  exact cut_line _ _ le hi

theorem product (hi : i+4*(C.scale d).gap≤l.length) :
    ((K.reader C d).sig (C.scale d) l i).prefixProduct =
    T.prod (part l i ((K.reader C d).stop (C.scale d) l i)) := by
  let q := (K.reader C d).stop (C.scale d) l i
  let θ := (C.grid d (C.view d l i) 0).finish K.J.N
  have th : q=i+θ.toNat+2*(C.scale d).H := rfl
  have sz := C.sizes d
  have bd := scalar_bounds (C.valid d (C.view d l i))
  have bound : 0<θ ∧ θ≤K.J.N+1 := bd.2.2
  have gap := K.gap C d
  have eq : θ+20*K.J.N=q-(i:Int) := by omega
  change (K.evaluate (C.view d l i) (C.grid d (C.view d l i))).prefixProduct=T.prod (part l i q)
  rw [K.evalProduct _ (C.valid d (C.view d l i))]
  change T.prod (cut (C.view d l i) 0 (θ+20*K.J.N))=_
  rw [eq,K.in_view C d (j:=q) (by omega) (by omega) (by omega)]

theorem align (pc : i≤c) (ch : c≤i+(C.scale d).H) (l : Word A) :
    Same 0 (30*K.J.N) (shift (C.view d l i) (c-i)) (C.view d l c) := by
  have := C.sizes d
  have := K.gap C d
  have := C.positive
  exact fun v lo hi => (C.align_view l d pc v lo (by omega)).symm

theorem theta (l : Word A) (i : Nat) :
    (((K.reader C d).theta (C.scale d) l i):Int)=
      i+(C.grid d (C.view d l i) 0).finish K.J.N := by
  have := scalar_bounds (C.valid d (C.view d l i))
  change ((i+((C.grid d (C.view d l i) 0).finish K.J.N).toNat:Nat):Int)=_
  omega

theorem contact (safe : K.Safe C d l) (hi : i+4*(C.scale d).gap≤l.length)
    (pc : i≤c) (ch : c≤i+(C.scale d).H)
    {w b : Claim M V} {z : Nat} {S : Signal M V → Prop}
    (left : (K.reader C d).left (part l i c) w)
    (arm : (K.reader C d).arm (C.scale d) l c b z S) :
    Direct T w b ((K.reader C d).sig (C.scale d) l i) ∨
    w=b ∧ c+z=(K.reader C d).theta (C.scale d) l i+(C.scale d).H ∧
      S ((K.reader C d).sig (C.scale d) l i) := by
  have := C.sizes d
  have := K.gap C d
  have := C.positive
  have move := fun x a b => C.visibility (x:=x) safe hi pc ch ⟨a,b⟩
  have use : K.left (cut (C.view d l i) 0 (c-i : Int)) w := by
    rw [K.in_view C d pc (by omega) (by omega)]
    exact left
  rcases K.literal (C.valid d _) (by omega) (K.align C d pc ch l) move use arm with dir|⟨e,off,ok⟩
  · exact .inl dir
  · have := K.theta C d l i
    exact .inr ⟨e,by omega,ok⟩


theorem supply (safe : K.Safe C d l) (hi : i+4*(C.scale d).gap≤l.length)
    (h : Claim M V) :
    ∃ c z S, i≤c ∧ c≤i+(C.scale d).H ∧ (K.reader C d).left (part l i c) h ∧
      (K.reader C d).arm (C.scale d) l c h z S ∧
      c+z=(K.reader C d).theta (C.scale d) l i+(C.scale d).H ∧
      S ((K.reader C d).sig (C.scale d) l i) ∧
      ∀ s, S s → s=(K.reader C d).sig (C.scale d) l i ∨ Direct T h h s := by
  obtain ⟨a,lo,le,yes⟩ :=
    K.literal_supply (C.valid d (C.view d l i)) (C.view d l i) h
  let c := i+a.toNat
  have := C.sizes d
  have := K.gap C d
  have := C.positive
  have eq : (c:Int)-i=a := by unfold c; omega
  have pc : i≤c := by omega
  have ch : c≤i+(C.scale d).H := by omega
  have align := K.align C d pc ch l
  have move := C.visibility (x:= -a) safe hi pc ch ⟨by omega,by omega⟩
  rw [eq] at align
  rw [eq,show -a+a=0 by omega] at move
  obtain ⟨z,S,left,right,off,ok,test⟩ := yes _ _ align move
  have := K.theta C d l i
  rw [←eq,K.in_view C d pc (by omega) (by omega)] at left
  exact ⟨c,z,S,pc,ch,left,right,by omega,ok,test⟩

theorem inputs (L : Lang A) (good : ∀ w, L w → K.Safe C d w) :
    Inputs L T (C.scale d) (K.reader C d) where
  spaced := fun _ _ _ _ => K.space C d
  dense := fun w hw _ => K.dense C d (good w hw)
  bound := K.bound C d
  settled := fun _ _ _ _ a b e _ => K.settled C d a b e
  product := fun _ _ _ _ hi => K.product C d hi
  contact := fun w hw _ _ hi _ lo u _ _ _ _ => K.contact C d (good w hw) hi lo u
  supply := fun w hw _ _ hi => K.supply C d (good w hw) hi

end Core
end GSH.High
