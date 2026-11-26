import AesSboxSlp

/-!
# WitnessA35D3G140GD25: Kernel-Verified Forward AES S-Box SLP (A=35, AD=3, G=140, GD=25)

Forward AES S-box (A=35, AD=3, G=140, GD=25, XX=105): strictly dominates NIST usnistgov/Circuits (commit 12030e3) aes-sbox-a35-ad3-g141-gd25 at GD=25.

Exact metrics (certified in the Lean 4 kernel with `decide +kernel`, zero `sorry`, zero `native_decide`):
- `#AND (A)`        = 35
- `AND depth (AD)`  = 3
- `#Gates (G)`      = 140 (35 AND + 70 XOR + 35 XNOR; 0 NOT gates)
- `Gate depth (GD)` = 25
- `256/256` exact agreement with FIPS-197 (`aesSboxLut` and algebraic `GF(2^8)` `aesSboxAlg`).
-/

namespace WitnessA35D3G140GD25

open AesSboxMc AesSboxSlp

def aesSbox_a35_ad3_g140_gd25 : SlpCircuit where
  gates := [
    ⟨.xnor,   1,   6⟩, -- w8: t1
    ⟨.xor ,   2,   5⟩, -- w9: t2
    ⟨.xnor,   9,   8⟩, -- w10: t3
    ⟨.xnor,  10,   0⟩, -- w11: t4
    ⟨.xnor,   4,   5⟩, -- w12: t5
    ⟨.and ,   1,   9⟩, -- w13: a1
    ⟨.and ,   8,   9⟩, -- w14: a2
    ⟨.xnor,  11,   4⟩, -- w15: t6
    ⟨.and ,   1,  15⟩, -- w16: a3
    ⟨.and ,  15,  10⟩, -- w17: a4
    ⟨.xnor,   2,   7⟩, -- w18: t7
    ⟨.xor ,  14,  16⟩, -- w19: t8
    ⟨.xor ,   6,   7⟩, -- w20: t9
    ⟨.xnor,  20,   0⟩, -- w21: t10
    ⟨.and ,   4,  21⟩, -- w22: a5
    ⟨.xor ,   4,   7⟩, -- w23: t11
    ⟨.xor ,   7,  12⟩, -- w24: t12
    ⟨.xnor,   3,  21⟩, -- w25: t13
    ⟨.xor ,  25,   1⟩, -- w26: t14
    ⟨.xnor,  25,  11⟩, -- w27: t15
    ⟨.xnor,  25,  18⟩, -- w28: t16
    ⟨.and ,  12,  28⟩, -- w29: a6
    ⟨.xnor,  24,  26⟩, -- w30: t17
    ⟨.and ,  27,  23⟩, -- w31: a7
    ⟨.xor ,  22,  30⟩, -- w32: t18
    ⟨.xnor,  11,  30⟩, -- w33: t19
    ⟨.and ,  33,  26⟩, -- w34: a8
    ⟨.xor ,  31,  34⟩, -- w35: t20
    ⟨.xnor,   8,  23⟩, -- w36: t21
    ⟨.xor ,  36,  25⟩, -- w37: t22
    ⟨.and ,  24,  36⟩, -- w38: a9
    ⟨.xor ,  13,  38⟩, -- w39: t23
    ⟨.xor ,  33,  36⟩, -- w40: t24
    ⟨.and ,  40,  11⟩, -- w41: a10
    ⟨.xor ,  39,  34⟩, -- w42: t25
    ⟨.xor ,  42,  17⟩, -- w43: t26
    ⟨.and ,  37,  18⟩, -- w44: a11
    ⟨.xor ,  32,  44⟩, -- w45: t27
    ⟨.xor ,  45,  19⟩, -- w46: t28
    ⟨.xor ,  38,  44⟩, -- w47: t29
    ⟨.xnor,  18,  43⟩, -- w48: t30
    ⟨.xor ,  45,  31⟩, -- w49: t31
    ⟨.xnor,  29,  49⟩, -- w50: t32
    ⟨.xor ,  50,  10⟩, -- w51: t33
    ⟨.xor ,  42,  46⟩, -- w52: t34
    ⟨.xor ,  51,  33⟩, -- w53: t35
    ⟨.xnor,  52,  10⟩, -- w54: t36
    ⟨.xor ,  50,   5⟩, -- w55: t37
    ⟨.xnor,  53,  52⟩, -- w56: t38
    ⟨.and ,  51,  54⟩, -- w57: a12
    ⟨.xor ,  16,  57⟩, -- w58: t39
    ⟨.xnor,  56,  25⟩, -- w59: t40
    ⟨.xnor,   1,  52⟩, -- w60: t41
    ⟨.xor ,  27,  53⟩, -- w61: t42
    ⟨.xnor,  60,  21⟩, -- w62: t43
    ⟨.xor ,  61,   2⟩, -- w63: t44
    ⟨.xor ,   9,  59⟩, -- w64: t45
    ⟨.xor ,  18,  52⟩, -- w65: t46
    ⟨.xor ,  25,  54⟩, -- w66: t47
    ⟨.xor ,  36,  54⟩, -- w67: t48
    ⟨.xor ,  60,  48⟩, -- w68: t49
    ⟨.xor ,   9,  53⟩, -- w69: t50
    ⟨.xor ,  62,  30⟩, -- w70: t51
    ⟨.xor ,  61,  15⟩, -- w71: t52
    ⟨.xnor,  63,  56⟩, -- w72: t53
    ⟨.xnor,  64,  11⟩, -- w73: t54
    ⟨.xnor,  35,  54⟩, -- w74: t55
    ⟨.xor ,  74,  43⟩, -- w75: t56
    ⟨.and ,  60,  50⟩, -- w76: a13
    ⟨.and ,  69,  62⟩, -- w77: a14
    ⟨.and ,  67,  53⟩, -- w78: a15
    ⟨.and ,  70,  55⟩, -- w79: a16
    ⟨.xor ,  78,  79⟩, -- w80: t57
    ⟨.xnor,  63,  47⟩, -- w81: t58
    ⟨.and ,  61,  59⟩, -- w82: a17
    ⟨.and ,  65,  73⟩, -- w83: a18
    ⟨.and ,  72,  68⟩, -- w84: a19
    ⟨.and ,  64,  71⟩, -- w85: a20
    ⟨.xor ,  57,  82⟩, -- w86: t59
    ⟨.xor ,  86,  75⟩, -- w87: t60
    ⟨.xor ,  78,  85⟩, -- w88: t61
    ⟨.xor ,  14,  88⟩, -- w89: t62
    ⟨.xor ,  76,  89⟩, -- w90: t63
    ⟨.xor ,  58,  90⟩, -- w91: t64
    ⟨.xor ,  30,  63⟩, -- w92: t65
    ⟨.and ,  66,  92⟩, -- w93: a21
    ⟨.xor ,  41,  74⟩, -- w94: t66
    ⟨.xor ,  94,  79⟩, -- w95: t67
    ⟨.xor ,  94,  49⟩, -- w96: t68
    ⟨.xor ,  95,  82⟩, -- w97: t69
    ⟨.xor ,  81,  97⟩, -- w98: t70
    ⟨.xor ,  88,  98⟩, -- w99: t71
    ⟨.xor ,  89,  94⟩, -- w100: t72
    ⟨.xor ,  90,  97⟩, -- w101: t73
    ⟨.xor ,  83, 101⟩, -- w102: t74
    ⟨.xor , 100, 102⟩, -- w103: t75
    ⟨.xor ,  73,  96⟩, -- w104: t76
    ⟨.xnor, 104,  68⟩, -- w105: t77
    ⟨.and ,  56, 104⟩, -- w106: a22
    ⟨.and , 105,  63⟩, -- w107: a23
    ⟨.xnor, 106, 107⟩, -- w108: t78
    ⟨.xnor,  84, 104⟩, -- w109: t79
    ⟨.xnor, 109, 107⟩, -- w110: t80
    ⟨.xor , 109, 106⟩, -- w111: t81
    ⟨.and , 108,  99⟩, -- w112: a24
    ⟨.and , 100, 108⟩, -- w113: a25
    ⟨.and , 111,  87⟩, -- w114: a26
    ⟨.xor ,  93,  98⟩, -- w115: t82
    ⟨.xor , 115,  77⟩, -- w116: t83
    ⟨.xor , 116,  80⟩, -- w117: t84
    ⟨.and , 111, 117⟩, -- w118: a27
    ⟨.and , 110,  91⟩, -- w119: a28
    ⟨.and , 102, 110⟩, -- w120: a29
    ⟨.and , 103, 111⟩, -- w121: a30
    ⟨.xor , 101, 115⟩, -- w122: t85
    ⟨.xor ,  75, 116⟩, -- w123: t86
    ⟨.xor , 122,  99⟩, -- w124: t87
    ⟨.xor ,  91, 117⟩, -- w125: t88
    ⟨.xor ,  86, 116⟩, -- w126: t89
    ⟨.and , 126, 108⟩, -- w127: a31
    ⟨.and , 125, 108⟩, -- w128: a32
    ⟨.and , 110, 123⟩, -- w129: a33
    ⟨.and , 110, 122⟩, -- w130: a34
    ⟨.and , 124, 111⟩, -- w131: a35
    ⟨.xor , 113, 120⟩, -- w132: t90
    ⟨.xnor, 119, 128⟩, -- w133: S6
    ⟨.xor , 133, 132⟩, -- w134: S7
    ⟨.xor , 118, 119⟩, -- w135: t91
    ⟨.xor , 114, 129⟩, -- w136: t92
    ⟨.xnor, 136, 134⟩, -- w137: S3
    ⟨.xor , 112, 136⟩, -- w138: t93
    ⟨.xor , 131, 138⟩, -- w139: t94
    ⟨.xnor, 139, 134⟩, -- w140: S0
    ⟨.xor , 127, 129⟩, -- w141: t95
    ⟨.xnor, 141, 133⟩, -- w142: S5
    ⟨.xor , 120, 121⟩, -- w143: t96
    ⟨.xor , 143, 140⟩, -- w144: S4
    ⟨.xnor, 130, 133⟩, -- w145: t97
    ⟨.xnor, 145, 138⟩, -- w146: S1
    ⟨.xnor, 135, 132⟩ -- w147: S2
  ]
  outs := [140, 146, 147, 137, 144, 142, 133, 134]

theorem aesSbox_a35_ad3_g140_gd25_cert :
    IsAesSboxSlp aesSbox_a35_ad3_g140_gd25 35 3 140 25 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel,
   eval_eq_aesSboxLut_of_evalAll256 aesSbox_a35_ad3_g140_gd25 (by decide +kernel)⟩

theorem aesSbox_a35_ad3_g140_gd25_cert_alg :
    ∀ x : BitVec 8, aesSbox_a35_ad3_g140_gd25.eval x = aesSboxAlg x :=
  aesSbox_a35_ad3_g140_gd25_cert.eq_alg

#print axioms aesSbox_a35_ad3_g140_gd25_cert

end WitnessA35D3G140GD25
