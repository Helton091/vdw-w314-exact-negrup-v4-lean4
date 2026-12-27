module

public import NegRupEngineV4
public import W314States
public import W314Shard00
public import W314Shard01
public import W314Shard02
public import W314Shard03
public import W314Shard04
public import W314Shard05
public import W314Shard06
public import W314Shard07
public import W314Shard08
public import W314Shard09
public import W314Shard10
public import W314Shard11
public import W314Shard12
public import W314Shard13
public import W314Shard14
public import W314Shard15
public import W314Shard16
public import W314Shard17
public import W314Shard18
public import W314Shard19
public import W314Shard20
public import W314Shard21
public import W314Shard22
public import W314Shard23
public import W314Shard24
public import W314Shard25
public import W314Shard26
public import W314Shard27
public import W314Shard28
public import W314Shard29
public import W314Shard30
public import W314Shard31
public import W314Shard32
public import W314Shard33
public import W314Shard34
public import W314Shard35
public import W314Shard36
public import W314Shard37
public import W314Shard38
public import W314Shard39
public import W314Shard40
public import W314Shard41
public import W314Shard42
public import W314Shard43
public import W314Shard44
public import W314Shard45
public import W314Shard46
public import W314Shard47
public import W314Shard48
public import W314Shard49
public import W314Shard50
public import W314Shard51
public import W314Shard52
public import W314Shard53
public import W314Shard54
public import W314Shard55
public import W314Shard56
public import W314Shard57
public import W314Shard58
public import W314Shard59
public import W314Shard60
public import W314Shard61
public import W314Shard62
public import W314Shard63

@[expose] public section

/-!
# Complete 64-Shard Upper-Bound Refutation for `W(3, 14) <= 186`

Composes all 64 independent pure-`Init` shards (`11,013` blocks, `45,105,389` packed 16-bit
instructions, `9,540,433` leaves) to reach the empty stack and establish `∀ f, ¬ Valid 186 14 f`
under `[propext]` alone.
-/

namespace NegRupV4

open W314States

/-- Compositional reachability of the empty stack across all 64 shards (`11,013` blocks). -/
theorem reach_186_14 : Reach 186 14 [] :=
  let p00 : Reach 186 14 b00 := root (n := 186) (k := 14) (by decide)
  let p01 := W314Shard00.shard_00 p00
  let p02 := W314Shard01.shard_01 p01
  let p03 := W314Shard02.shard_02 p02
  let p04 := W314Shard03.shard_03 p03
  let p05 := W314Shard04.shard_04 p04
  let p06 := W314Shard05.shard_05 p05
  let p07 := W314Shard06.shard_06 p06
  let p08 := W314Shard07.shard_07 p07
  let p09 := W314Shard08.shard_08 p08
  let p10 := W314Shard09.shard_09 p09
  let p11 := W314Shard10.shard_10 p10
  let p12 := W314Shard11.shard_11 p11
  let p13 := W314Shard12.shard_12 p12
  let p14 := W314Shard13.shard_13 p13
  let p15 := W314Shard14.shard_14 p14
  let p16 := W314Shard15.shard_15 p15
  let p17 := W314Shard16.shard_16 p16
  let p18 := W314Shard17.shard_17 p17
  let p19 := W314Shard18.shard_18 p18
  let p20 := W314Shard19.shard_19 p19
  let p21 := W314Shard20.shard_20 p20
  let p22 := W314Shard21.shard_21 p21
  let p23 := W314Shard22.shard_22 p22
  let p24 := W314Shard23.shard_23 p23
  let p25 := W314Shard24.shard_24 p24
  let p26 := W314Shard25.shard_25 p25
  let p27 := W314Shard26.shard_26 p26
  let p28 := W314Shard27.shard_27 p27
  let p29 := W314Shard28.shard_28 p28
  let p30 := W314Shard29.shard_29 p29
  let p31 := W314Shard30.shard_30 p30
  let p32 := W314Shard31.shard_31 p31
  let p33 := W314Shard32.shard_32 p32
  let p34 := W314Shard33.shard_33 p33
  let p35 := W314Shard34.shard_34 p34
  let p36 := W314Shard35.shard_35 p35
  let p37 := W314Shard36.shard_36 p36
  let p38 := W314Shard37.shard_37 p37
  let p39 := W314Shard38.shard_38 p38
  let p40 := W314Shard39.shard_39 p39
  let p41 := W314Shard40.shard_40 p40
  let p42 := W314Shard41.shard_41 p41
  let p43 := W314Shard42.shard_42 p42
  let p44 := W314Shard43.shard_43 p43
  let p45 := W314Shard44.shard_44 p44
  let p46 := W314Shard45.shard_45 p45
  let p47 := W314Shard46.shard_46 p46
  let p48 := W314Shard47.shard_47 p47
  let p49 := W314Shard48.shard_48 p48
  let p50 := W314Shard49.shard_49 p49
  let p51 := W314Shard50.shard_50 p50
  let p52 := W314Shard51.shard_51 p51
  let p53 := W314Shard52.shard_52 p52
  let p54 := W314Shard53.shard_53 p53
  let p55 := W314Shard54.shard_54 p54
  let p56 := W314Shard55.shard_55 p55
  let p57 := W314Shard56.shard_56 p56
  let p58 := W314Shard57.shard_57 p57
  let p59 := W314Shard58.shard_58 p58
  let p60 := W314Shard59.shard_59 p59
  let p61 := W314Shard60.shard_60 p60
  let p62 := W314Shard61.shard_61 p61
  let p63 := W314Shard62.shard_62 p62
  W314Shard63.shard_63 p63

/-- Pure-`Init` upper bound: no 2-colouring of `{0, ..., 185}` avoids red 3-APs and blue 14-APs. -/
theorem U14 : ∀ f, ¬ Valid 186 14 f :=
  finish reach_186_14

end NegRupV4
