-- ІО-32 Браславець Іван, варіант 2
-- Тип:           Мультиплексорний, 8 регістрів
-- Розрядність:   16
-- Об'єм вибірки: 10000
-- Складність:    Лінійна

import Data.Word
import Data.Bits
import Data.Bool
import Data.Bifunctor
import Control.Monad
import Data.List

-- ========================
-- UTILITIES
-- ========================

replaceAt :: [a] -> Int -> a -> [a]
replaceAt [] _ _ = []
replaceAt (_:xs) 0 x = x:xs
replaceAt (x:xs) n v = x : replaceAt xs (n - 1) v 

ifoldr :: (Int -> a -> b -> b) -> b -> [a] -> b
ifoldr f b0 xs = fst $ foldr (\a (acc, i) -> (f i a acc, i + 1)) (b0, 0) xs

mkFromBits :: Bits a => [Bool] -> a
mkFromBits = ifoldr (\i b acc -> bool acc (acc .|. bit i) b) zeroBits

-- NOTE: (+ 1) is always assumed to be present
mkPolynomial :: Bits a => [Int] -> a
mkPolynomial = foldr (\i acc -> acc .|. bit (i - 1)) zeroBits

bitsToStringN :: Bits a => a -> Int -> String
bitsToStringN _ 0 = ""
bitsToStringN bits n = (bool '0' '1' $ testBit bits (n - 1)) : bitsToStringN bits (n - 1)

bitsToString :: FiniteBits a => a -> String
bitsToString bits = bitsToStringN bits (finiteBitSize bits)

type Register = Word16




-- ========================
-- GENERATORS
-- ========================

class RNG rng where
  generate :: rng -> (Bool, rng)
  prepare  :: rng -> rng
  
  
  

data LFSR = LFSR {
  polynomial :: Register,
  register   :: Register
} deriving Eq
        
instance RNG LFSR where
  generate (LFSR polynomial register) = (result, nextState)
    where result = testBit register 15
          bitSum = 1 + popCount (register .&. polynomial)
          newBit = bool zeroBits (bit 0) $ bitSum `mod` 2 == 1
          nextState = LFSR polynomial (register .<<. 1 .|. newBit)
          
  -- NOTE: discard first 16 bits since they are the seed verbatim
  prepare lfsr = snd $ random_applyState random_word16 lfsr
  

instance Show LFSR where
  show (LFSR polynomial register) = "Reg: " ++ bitsToString register ++ "\nPol: " ++ bitsToString polynomial
  
  
  
  
  
data MUX = MUX {
  channels :: [LFSR],
  control  :: [LFSR]
}

instance RNG MUX where
  generate (MUX channels control) = (result, MUX channels' control')
    where (channel, control') = first mkFromBits . unzip . map (random_applyState random_bool) $ control
          (result, channel') = random_applyState random_bool $ channels !! channel
          channels' = replaceAt channels channel channel'
          
  prepare (MUX channels control) = MUX (map prepare channels) (map prepare control)
  
mkMux :: Register -> [Register] -> [Register] -> MUX
mkMux polynomial channels control = MUX (p channels) (p control)
  where p = map $ LFSR polynomial
  
instance Show MUX where
  show (MUX channels control) = 
         "Polynomials: " ++ polynomials ++
         "\nChannels:\n" ++ join (intersperse "\n" $ map (\(LFSR _ r) -> bitsToString r) channels) ++
         "\nControl:\n"  ++ join (intersperse "\n" $ map (\(LFSR _ r) -> bitsToString r) control)
    where polynomials = show $ map polynomial channels ++ map polynomial control








data ExtraState = Extra {
  d :: Int,
  s :: [Int],
  sn :: Int
} deriving Show

data LinearDifficultyState = LDS {
  polyc :: [Int],
  polyb :: [Int],
  x :: Int,
  difficulty :: Int,
  iteration :: Int,
  extra :: ExtraState,
  
  states :: [LinearDifficultyState]
} deriving Show




trimPolynome :: [Int] -> [Int]
trimPolynome [] = []
trimPolynome (1:xs) = 1 : trimPolynome xs
trimPolynome (0:xs) = if elem 1 xs then 0 : trimPolynome xs else []



setExtra :: LinearDifficultyState -> ExtraState -> LinearDifficultyState
setExtra (LDS polyc polyb x difficulty iteration _ states) extra = LDS polyc polyb x difficulty iteration extra states

modifyPolyc polyc polyb x = zipWith (.^.) (polyc ++ replicate 100 0) (replicate x 0 ++ polyb ++ replicate 100 0)
clearStates (LDS polyc polyb x difficulty iteration extra states) = LDS polyc polyb x difficulty iteration extra (map clearOne states)
    where clearOne (LDS polyc polyb x difficulty iteration extra states) = LDS polyc polyb x difficulty iteration extra []

calculateLinearDifficulty :: [Bool] -> LinearDifficultyState
calculateLinearDifficulty bits = clearStates $ go (LDS [1] [1] 1 0 0 (Extra 0 [] 0) []) (map (bool 0 1) bits)
  where checkPolynome xs ys = (sum $ zipWith (*) xs ys) `mod` 2
        
        go state@(LDS polyc polyb x difficulty iteration _ states) bits@(b:bs)
          | length bits == iteration = state
          | otherwise =
             let s = reverse $ take difficulty . drop (iteration - difficulty) $ bits in
             let sn = bits !! iteration in
             --let d = (sn + checkPolynome (take (length polyc - 1) polyc) s) `mod` 2 in
             let d = (sn + checkPolynome (drop 1 polyc) s) `mod` 2 in
             case d of
                1 -> if 2 * difficulty > iteration
                       then
                         go (LDS (trimPolynome $ modifyPolyc polyc polyb x) polyb (x + 1) difficulty (iteration + 1) (Extra 4 s sn) []) bits
                       else
                         go (LDS (trimPolynome $ modifyPolyc polyc polyb x) polyc 1 (iteration + 1 - difficulty) (iteration + 1) (Extra 5 s sn) []) bits
                otherwise -> go (LDS polyc polyb (x + 1) difficulty (iteration + 1) (Extra 0 s sn) []) bits
            
            
-- ========================
-- RANDOM
-- ========================

data Random rng a = Random (rng -> (a, rng))

instance Functor (Random rng) where
  fmap f (Random r) = Random $ \rng -> first f (r rng)
  
instance Applicative (Random rng) where
  pure v = Random $ \rng -> (v, rng)
  (Random rf) <*> (Random ra) = Random $ \rng0 -> 
    let (f, rng1) = rf rng0 in
    let (a, rng2) = ra rng1 in
    (f a, rng2)
    
instance Monad (Random rng) where
  return = pure
  (Random ra) >>= fmb = Random $ \rng0 ->
    let (a, rng1) = ra rng0 in
    let (Random mb) = fmb a in
    mb rng1
    
    
    
    
random_bool :: RNG rng => Random rng Bool
random_bool = Random generate

random_bits :: forall a rng . (RNG rng, FiniteBits a, Bits a) => Random rng a
random_bits = do
  bits <- replicateM (finiteBitSize (zeroBits :: a)) random_bool
  return $ mkFromBits bits
  
random_word16 :: RNG rng => Random rng Word16
random_word16 = random_bits
  
random_register :: RNG rng => Random rng Register
random_register = random_bits
  
random_word32 :: RNG rng => Random rng Word32
random_word32 = random_bits
  
random_n :: RNG rng => Random rng a -> Int -> Random rng [a]
random_n ra n = replicateM n ra 
  
  
random_applyState :: RNG rng => Random rng a -> rng -> (a, rng)
random_applyState (Random r) rng = r rng

random_apply :: RNG rng => Random rng a -> rng -> a
random_apply (Random r) rng = fst (r rng)




main :: IO ()
main = do
  let polynomial16 = mkPolynomial [ 1, 3, 12, 16 ]

  let seed = 65534
  let lfsr = prepare $ LFSR polynomial16 seed
  
  let sample = random_apply (random_n random_word16 (5)) lfsr
  print $ length $ filter (== seed) sample
  print $ minimum sample
  print $ maximum sample
  print $ map bitsToString sample
  
  let mux = prepare $ mkMux polynomial16 [0, 1, 2, 3, 4, 5, 6, 7] [8, 9, 10]
  let (a, mux') = random_applyState random_bool mux
  
  print mux
  print mux'
  print a
  
  --print $ calculateLinearDifficulty [ True, False, True, False, True, True, False, False, True, False, False, False, True, True, True ]
  --print $ calculateLinearDifficulty [ True, False, True, False, True, False, True, False, True, False, True, False, True, False, True, False ]
  print $ calculateLinearDifficulty $ random_apply (random_n random_bool 10000) lfsr
  
  
  
  
  
  
  
