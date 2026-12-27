/*@ contract Byte.distance; @*/
int byte_distance(unsigned char a, unsigned char b)
{
    return a >= b ? a - b : b - a;
}
