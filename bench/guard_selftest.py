import time
b = []
while True:
    b.append(bytearray(64 << 20))
    for i in range(0, len(b[-1]), 4096): b[-1][i] = 1
    time.sleep(0.05)
