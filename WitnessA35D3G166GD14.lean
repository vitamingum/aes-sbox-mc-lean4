import AesSboxSlp

/-!
# WitnessA35D3G166GD14: Kernel-Verified Forward AES S-Box SLP (A=35, AD=3, G=166, GD=14)

Forward AES S-box (A=35, AD=3, G=166, GD=14, XX=131): strictly dominates NIST usnistgov/Circuits (commit 12030e3) aes-sbox-a35-ad3-g172-gd14 by 6 gates at GD=14.

Exact metrics (certified in the Lean 4 kernel with `decide +kernel`, zero `sorry`, zero `native_decide`):
- `#AND (A)`        = 35
- `AND depth (AD)`  = 3
- `#Gates (G)`      = 166 (35 AND + 92 XOR + 39 XNOR; 0 NOT gates)
- `Gate depth (GD)` = 14
- `256/256` exact agreement with FIPS-197 (`aesSboxLut` and algebraic `GF(2^8)` `aesSboxAlg`).
-/

namespace WitnessA35D3G166GD14

open AesSboxMc AesSboxSlp

def aesSbox_a35_ad3_g166_gd14 : SlpCircuit where
  gates := [
    ⟨.xor ,   0,   3⟩, -- w8: t1
    ⟨.xnor,   8,   6⟩, -- w9: t2
    ⟨.xnor,   2,   4⟩, -- w10: t3
    ⟨.xor ,   1,   6⟩, -- w11: t4
    ⟨.xor ,   5,   6⟩, -- w12: t5
    ⟨.xor ,   0,   2⟩, -- w13: t6
    ⟨.xnor,  12,   7⟩, -- w14: t7
    ⟨.xor ,   2,   5⟩, -- w15: t8
    ⟨.xor ,  15,  11⟩, -- w16: t9
    ⟨.xnor,   0,  12⟩, -- w17: t10
    ⟨.xor ,   1,   5⟩, -- w18: t11
    ⟨.xnor,   0,  14⟩, -- w19: t12
    ⟨.xor ,   2,  12⟩, -- w20: t13
    ⟨.and ,  10,  18⟩, -- w21: a1
    ⟨.xor ,  21,  12⟩, -- w22: t14
    ⟨.and ,  20,   3⟩, -- w23: a2
    ⟨.xnor,   3,  18⟩, -- w24: t15
    ⟨.xor ,   4,  19⟩, -- w25: t16
    ⟨.xor ,   3,   7⟩, -- w26: t17
    ⟨.xor ,  26,  15⟩, -- w27: t18
    ⟨.xor ,  11,  13⟩, -- w28: t19
    ⟨.xor ,  26,   1⟩, -- w29: t20
    ⟨.xnor,  14,  15⟩, -- w30: t21
    ⟨.xnor,   4,   8⟩, -- w31: t22
    ⟨.xor ,  27,   1⟩, -- w32: t23
    ⟨.xor ,   4,  16⟩, -- w33: t24
    ⟨.xor ,  26,  16⟩, -- w34: t25
    ⟨.xor ,   1,  25⟩, -- w35: t26
    ⟨.xor ,   4,   7⟩, -- w36: t27
    ⟨.xnor,  36,  13⟩, -- w37: t28
    ⟨.xor ,  36,   6⟩, -- w38: t29
    ⟨.and ,  28,  14⟩, -- w39: a3
    ⟨.xor ,  39,  26⟩, -- w40: t30
    ⟨.xor ,  39,  34⟩, -- w41: t31
    ⟨.and ,  37,   9⟩, -- w42: a4
    ⟨.and ,  27,  38⟩, -- w43: a5
    ⟨.xor ,   6,  43⟩, -- w44: t32
    ⟨.xor ,  42,  43⟩, -- w45: t33
    ⟨.xor ,  31,   7⟩, -- w46: t34
    ⟨.xnor,  16,  46⟩, -- w47: t35
    ⟨.and ,  46,   1⟩, -- w48: a6
    ⟨.and ,  31,  17⟩, -- w49: a7
    ⟨.xor ,  22,  49⟩, -- w50: t36
    ⟨.xnor,  10,  49⟩, -- w51: t37
    ⟨.xor ,  48,  23⟩, -- w52: t38
    ⟨.xnor,   4,  24⟩, -- w53: t39
    ⟨.xnor,  29,  31⟩, -- w54: t40
    ⟨.xnor,  31,  20⟩, -- w55: t41
    ⟨.and ,  24,  33⟩, -- w56: a8
    ⟨.and ,  55,  30⟩, -- w57: a9
    ⟨.xor ,  56,  57⟩, -- w58: t42
    ⟨.xor ,  19,  39⟩, -- w59: t43
    ⟨.xor ,  53,  39⟩, -- w60: t44
    ⟨.xor ,  20,  57⟩, -- w61: t45
    ⟨.xor ,  61,  52⟩, -- w62: t46
    ⟨.and ,  54,  46⟩, -- w63: a10
    ⟨.and ,  19,  32⟩, -- w64: a11
    ⟨.xor ,  59,  64⟩, -- w65: t47
    ⟨.xor ,  58,  29⟩, -- w66: t48
    ⟨.xor ,  60,  64⟩, -- w67: t49
    ⟨.xor ,  40,  64⟩, -- w68: t50
    ⟨.xor ,  41,  64⟩, -- w69: t51
    ⟨.xnor,  58,  68⟩, -- w70: t52
    ⟨.xnor,  58,  69⟩, -- w71: t53
    ⟨.xnor,  45,  50⟩, -- w72: t54
    ⟨.xnor,  58,  65⟩, -- w73: t55
    ⟨.xor ,  43,  51⟩, -- w74: t56
    ⟨.xor ,  72,  25⟩, -- w75: t57
    ⟨.xor ,  58,  67⟩, -- w76: t58
    ⟨.xor ,  74,  64⟩, -- w77: t59
    ⟨.xnor,  72,  35⟩, -- w78: t60
    ⟨.xor ,   5,  70⟩, -- w79: t61
    ⟨.xor ,  27,  71⟩, -- w80: t62
    ⟨.xnor,   8,  71⟩, -- w81: t63
    ⟨.xnor,  54,  70⟩, -- w82: t64
    ⟨.xor ,  73,  14⟩, -- w83: t65
    ⟨.xor ,  50,  66⟩, -- w84: t66
    ⟨.xor ,  73,  32⟩, -- w85: t67
    ⟨.xor ,  42,  62⟩, -- w86: t68
    ⟨.xor ,  44,  62⟩, -- w87: t69
    ⟨.xnor,  75,  46⟩, -- w88: t70
    ⟨.xnor,  38,  72⟩, -- w89: t71
    ⟨.xor ,   6,  72⟩, -- w90: t72
    ⟨.xor ,  72,  55⟩, -- w91: t73
    ⟨.xnor,  91,  10⟩, -- w92: t74
    ⟨.xnor,  91,  37⟩, -- w93: t75
    ⟨.xnor,  33,  91⟩, -- w94: t76
    ⟨.and ,  92,  79⟩, -- w95: a12
    ⟨.and ,  78,  70⟩, -- w96: a13
    ⟨.and ,  82,  88⟩, -- w97: a14
    ⟨.xor ,  95,  97⟩, -- w98: t77
    ⟨.and ,  75,  71⟩, -- w99: a15
    ⟨.and ,  93,  80⟩, -- w100: a16
    ⟨.xor ,  96,  99⟩, -- w101: t78
    ⟨.and ,  91,  73⟩, -- w102: a17
    ⟨.xor ,  99, 102⟩, -- w103: t79
    ⟨.and ,  76,  90⟩, -- w104: a18
    ⟨.and ,  81,  89⟩, -- w105: a19
    ⟨.xor , 104,  96⟩, -- w106: t80
    ⟨.xor ,  86,  97⟩, -- w107: t81
    ⟨.xor , 106,  66⟩, -- w108: t82
    ⟨.xnor, 101,  87⟩, -- w109: t83
    ⟨.and ,  85,  72⟩, -- w110: a20
    ⟨.xor , 110, 100⟩, -- w111: t84
    ⟨.xor , 103, 110⟩, -- w112: t85
    ⟨.xor , 103, 111⟩, -- w113: t86
    ⟨.xor ,  98,  84⟩, -- w114: t87
    ⟨.xor , 111, 105⟩, -- w115: t88
    ⟨.xor , 111, 108⟩, -- w116: t89
    ⟨.xor , 107, 112⟩, -- w117: t90
    ⟨.xor , 109, 113⟩, -- w118: t91
    ⟨.xor , 117, 116⟩, -- w119: t92
    ⟨.xor ,  61,  77⟩, -- w120: t93
    ⟨.xnor,  83,  94⟩, -- w121: t94
    ⟨.xor ,  63,  74⟩, -- w122: t95
    ⟨.xor , 122,  39⟩, -- w123: t96
    ⟨.xor , 123,  47⟩, -- w124: t97
    ⟨.xor ,  52,  74⟩, -- w125: t98
    ⟨.xnor, 125,  71⟩, -- w126: t99
    ⟨.xnor, 126, 120⟩, -- w127: t100
    ⟨.xor ,  23,  77⟩, -- w128: t101
    ⟨.xnor, 128,  75⟩, -- w129: t102
    ⟨.xor , 129,  96⟩, -- w130: t103
    ⟨.and , 120,  94⟩, -- w131: a21
    ⟨.xor , 124,  99⟩, -- w132: t104
    ⟨.xor , 131, 126⟩, -- w133: t105
    ⟨.xor , 132,  98⟩, -- w134: t106
    ⟨.xor , 106, 123⟩, -- w135: t107
    ⟨.xor , 135,  98⟩, -- w136: t108
    ⟨.and , 126,  83⟩, -- w137: a22
    ⟨.and , 127, 121⟩, -- w138: a23
    ⟨.xor , 112, 130⟩, -- w139: t109
    ⟨.xnor, 134, 115⟩, -- w140: t110
    ⟨.xor , 133, 138⟩, -- w141: t111
    ⟨.xnor, 133, 137⟩, -- w142: t112
    ⟨.xor ,  84, 135⟩, -- w143: t113
    ⟨.xnor, 137, 138⟩, -- w144: t114
    ⟨.xor , 140, 139⟩, -- w145: t115
    ⟨.and , 144, 109⟩, -- w146: a24
    ⟨.and , 142, 118⟩, -- w147: a25
    ⟨.and , 144, 117⟩, -- w148: a26
    ⟨.and , 141, 114⟩, -- w149: a27
    ⟨.and , 141, 113⟩, -- w150: a28
    ⟨.and , 142, 140⟩, -- w151: a29
    ⟨.and , 139, 144⟩, -- w152: a30
    ⟨.and , 141, 145⟩, -- w153: a31
    ⟨.and , 136, 142⟩, -- w154: a32
    ⟨.and , 143, 144⟩, -- w155: a33
    ⟨.and , 142, 116⟩, -- w156: a34
    ⟨.and , 141, 119⟩, -- w157: a35
    ⟨.xor , 154, 155⟩, -- w158: t116
    ⟨.xnor, 148, 156⟩, -- w159: S6
    ⟨.xnor, 159, 158⟩, -- w160: S5
    ⟨.xor , 149, 155⟩, -- w161: t117
    ⟨.xor , 146, 147⟩, -- w162: t118
    ⟨.xor , 157, 161⟩, -- w163: t119
    ⟨.xor , 146, 150⟩, -- w164: t120
    ⟨.xor , 164, 159⟩, -- w165: S2
    ⟨.xor , 151, 152⟩, -- w166: t121
    ⟨.xnor, 166, 165⟩, -- w167: S0
    ⟨.xor , 152, 158⟩, -- w168: t122
    ⟨.xnor, 168, 153⟩, -- w169: S1
    ⟨.xor , 148, 164⟩, -- w170: t123
    ⟨.xnor, 170, 157⟩, -- w171: S7
    ⟨.xor , 162, 166⟩, -- w172: S4
    ⟨.xor , 163, 170⟩ -- w173: S3
  ]
  outs := [167, 169, 165, 173, 172, 160, 159, 171]

theorem aesSbox_a35_ad3_g166_gd14_cert :
    IsAesSboxSlp aesSbox_a35_ad3_g166_gd14 35 3 166 14 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel,
   eval_eq_aesSboxLut_of_evalAll256 aesSbox_a35_ad3_g166_gd14 (by decide +kernel)⟩

theorem aesSbox_a35_ad3_g166_gd14_cert_alg :
    ∀ x : BitVec 8, aesSbox_a35_ad3_g166_gd14.eval x = aesSboxAlg x :=
  aesSbox_a35_ad3_g166_gd14_cert.eq_alg

#print axioms aesSbox_a35_ad3_g166_gd14_cert

end WitnessA35D3G166GD14
